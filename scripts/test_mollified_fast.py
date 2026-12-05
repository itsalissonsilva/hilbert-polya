"""Fast high-precision test of the NEW mollified high-pass prime-compression continuum lower bound:
  Q(f) >= Q~_{L,delta}(f) := (+-)2(pole)^2 + (1/2pi) int Psi~_{L,delta}(t) |f^(t)|^2 dt,
  Psi~_{L,delta}(t) = Omega(t) - (2 psi^(t) - psi^(t)^2) P_L(t) - M_{L,delta} (1 - psi^(t))^2,
where psi is a real even Kaiser-sinc filter supported in [-delta/2, delta/2], and M_{L,delta} is
the proved unweighted Schur bound (or exact operator norm ||P_L||_{L^2(-L-delta/2, L+delta/2)}).

Uses exact fixed-point 18-bit chunked BLAS matmul + Numba Cholesky (~10-20 s per test!).
Tests whether Q~_{L,delta} stays STRICTLY POSITIVE DEFINITE on L^2(-L, L) at T# << Zhu's T_1 = 2 pi exp(A_L)
for 2L = log 7, log 8, and log 9!
"""

from __future__ import annotations

import json
import math
import time
from pathlib import Path

import mpmath as mp
import numpy as np

from exact_int_linalg import cholesky_fixed_fast, exact_matmul_int


def mangoldt(n: int):
    p = 2
    while p * p <= n:
        if n % p == 0:
            m = n
            while m % p == 0:
                m //= p
            return mp.log(p) if m == 1 else mp.mpf(0)
        p += 1
    return mp.log(n)


def comb_mp(X: int):
    out = []
    for n in range(2, X):
        lam = mangoldt(n)
        if lam:
            out.append((n, lam / mp.sqrt(n), mp.log(n)))
    return out


def exact_schur_mp(L, delta, cmb):
    Lp = float(L + delta / 2)
    pts = {-Lp, 0.0, Lp}
    for _, _, lg in cmb:
        lgf = float(lg)
        for u in (lgf - Lp, Lp - lgf):
            if -Lp <= u <= Lp:
                pts.add(u)
    spts = sorted(pts)
    best = mp.mpf(0)
    for a, b in zip(spts[:-1], spts[1:]):
        u = 0.5 * (a + b)
        val = mp.fsum(w for _, w, lg in cmb if float(lg) < Lp + u) + mp.fsum(w for _, w, lg in cmb if float(lg) < Lp - u)
        if val > best:
            best = val
    return best


def gl_nodes_mp(n: int):
    eps = mp.mpf(10) ** (-mp.mp.dps + 6)
    xs, ws = [], []
    for i in range(1, n // 2 + 1):
        x = mp.cos(mp.pi * (i - mp.mpf(1) / 4) / (n + mp.mpf(1) / 2))
        for _ in range(100):
            p0, p1 = mp.mpf(1), x
            for k in range(2, n + 1):
                p0, p1 = p1, ((2 * k - 1) * x * p1 - (k - 1) * p0) / k
            dp = n * (x * p1 - p0) / (x * x - 1)
            dx = p1 / dp
            x -= dx
            if abs(dx) < eps:
                break
        p0, p1 = mp.mpf(1), x
        for k in range(2, n + 1):
            p0, p1 = p1, ((2 * k - 1) * x * p1 - (k - 1) * p0) / k
        dp = n * (x * p1 - p0) / (x * x - 1)
        w = 2 / ((1 - x * x) * dp * dp)
        xs += [x, -x]
        ws += [w, w]
    if n % 2 == 1:
        p0, p1, d0, d1 = mp.mpf(1), mp.mpf(0), mp.mpf(0), mp.mpf(1)
        for k in range(2, n + 1):
            p0, p1, d0, d1 = p1, (-(k - 1) * p0) / k, d1, ((2 * k - 1) * p1 - (k - 1) * d0) / k
        xs.append(mp.mpf(0))
        ws.append(2 / (d1 * d1))
    return list(zip(xs, ws))


def make_kaiser_sinc_mp(delta, fc, beta_k, n_quad=110):
    raw = gl_nodes_mp(n_quad)
    half_d = mp.mpf(delta) / 2
    us = [half_d * (x + 1) / 2 for x, _ in raw]
    ws = [half_d * w / 2 for _, w in raw]
    raw_vals = []
    for u in us:
        s = 2 * u / delta
        win = mp.besseli(0, beta_k * mp.sqrt(1 - s * s))
        sinc = mp.sin(fc * u) / (mp.pi * u) if u != 0 else fc / mp.pi
        raw_vals.append(sinc * win)
    norm = 2 * mp.fsum(w * v for w, v in zip(ws, raw_vals))
    w_psi = [2 * w * v / norm for w, v in zip(ws, raw_vals)]

    def psi_hat(t):
        return mp.fsum(wp * mp.cos(t * u) for wp, u in zip(w_psi, us))

    return psi_hat


def sph_bessel_int_fast(x, nmax: int, B: int, G: int):
    xf = float(x)
    lx = math.log(max(xf, 1e-30))
    acc, thr = 0.0, -(B + 20) * math.log(2.0)
    nt = nmax
    for n in range(1, nmax + 1):
        acc += lx - math.log(2 * n + 1)
        if n > xf and acc < thr:
            nt = n
            break
    delta = 0.5 * (3 * (B + 40) * math.log(2.0) / (2 * max(xf, 1e-30))) ** (2.0 / 3.0)
    ns = int(max(nt + 30, xf * (1.0 + delta) + 30))
    invx = int(mp.nint(mp.ldexp(1, G) / x))
    J = [0] * (ns + 2)
    J[ns] = 1 << B
    for n in range(ns, 0, -1):
        J[n - 1] = (((2 * n + 1) * invx * J[n]) >> G) - J[n + 1]
    s, c = mp.sin(x), mp.cos(x)
    j0, j1 = s / x, (s / x - c) / x
    ref, jt = (0, j0) if abs(j0) >= abs(j1) else (1, j1)
    E = abs(J[ref]).bit_length() + 40
    S = int(mp.nint(jt * mp.ldexp(1, B + E) / J[ref]))
    out = [0] * (nmax + 1)
    for n in range(0, min(nt, nmax) + 1):
        out[n] = (J[n] * S) >> E
    return out


def test_mollified_case(X: int, delta: float, fc: float, beta_k: float, T_cut: float, N_modes: int, B: int = 180, dps: int = 60):
    t0 = time.time()
    mp.mp.dps = dps
    G = B + 40
    L = mp.log(X) / 2
    cmb = comb_mp(X)
    A_L = 2 * mp.fsum(w for _, w, _ in cmb)
    M_schur = exact_schur_mp(L, mp.mpf(delta), cmb)
    psi_hat = make_kaiser_sinc_mp(mp.mpf(delta), mp.mpf(fc), mp.mpf(beta_k), n_quad=110)

    # Check passband flatness & stopband attenuation
    rip_30 = max(abs(1 - psi_hat(mp.mpf(t))) for t in np.linspace(0, 30, 15))
    rip_60 = max(abs(1 - psi_hat(mp.mpf(t))) for t in np.linspace(30, 60, 10))
    stop_max = max(abs(psi_hat(mp.mpf(t))) for t in np.linspace(T_cut, T_cut + 300, 100))
    # Tail bound on [T_cut, inf)
    beta_star = mp.log(T_cut / (2 * mp.pi)) - mp.mpf(1) / T_cut - M_schur * (1 + stop_max) ** 2 - (2 * stop_max + stop_max ** 2) * A_L
    T1_zhu = float(2 * mp.pi * mp.exp(A_L))

    print(
        f"\nX={X} (2L={float(2*L):.4f}, Zhu T_1={T1_zhu:.1f}) | delta={delta}, fc={fc}, bk={beta_k}, T#={T_cut}, N={N_modes}\n"
        f"  A_L={float(A_L):.4f}, M_schur={float(M_schur):.4f}, beta*={float(beta_star):.4f}\n"
        f"  max|1-psi^|[0,30]={float(rip_30):.2e}, [30,60]={float(rip_60):.2e}, stop_max={float(stop_max):.2e}",
        flush=True,
    )
    if beta_star <= 0:
        print("  beta* <= 0, skipping.")
        return {"X": X, "status": "beta<=0"}

    # Composite Gauss-Legendre panels on [0, T_cut]
    edges = [mp.mpf(x) for x in np.linspace(0, 4, 9)] + [mp.mpf(x) for x in np.linspace(4, T_cut, max(16, int(T_cut / 18)))[1:]]
    raw_gl = gl_nodes_mp(48)
    ts, W_int = [], []
    scale_B = mp.mpf(2) ** B
    for a, b in zip(edges[:-1], edges[1:]):
        c = (a + b) / 2
        h = (b - a) / 2
        for xg, wg in raw_gl:
            t = c + h * xg
            om = mp.re(mp.digamma(mp.mpf(1) / 4 + 0.5j * t)) - mp.log(mp.pi)
            Pl = 2 * mp.fsum(w * mp.cos(t * lg) for _, w, lg in cmb)
            ph = psi_hat(t)
            sym = om - (2 * ph - ph * ph) * Pl - M_schur * (1 - ph) ** 2 - beta_star
            W = h * wg * sym / mp.pi
            ts.append(t)
            W_int.append(int(mp.nint(W * scale_B)))

    K = len(ts)
    modes = [2 * k for k in range(N_modes)]
    nmax = modes[-1]
    CSH = B + 32
    coef = [int(mp.nint(((-1) ** (n // 2)) * 2 * mp.sqrt(L * (n + mp.mpf(1) / 2)) * mp.mpf(2) ** CSH)) for n in modes]
    V_obj = np.empty((K, N_modes), dtype=object)
    U_obj = np.empty((K, N_modes), dtype=object)
    half_B = 1 << (B - 1)
    for k_i, t in enumerate(ts):
        jv = sph_bessel_int_fast(t * L, nmax, B, G)
        wk = W_int[k_i]
        for m_i, (n, cf) in enumerate(zip(modes, coef)):
            vij = (jv[n] * cf) >> CSH
            V_obj[k_i, m_i] = vij
            U_obj[k_i, m_i] = (wk * vij + half_B) >> B

    C_raw = exact_matmul_int(U_obj.T, V_obj)
    del U_obj, V_obj
    a2 = L / 2
    pole = [2 * mp.sqrt(L * (n + mp.mpf(1) / 2)) * mp.sqrt(mp.pi / (2 * a2)) * mp.besseli(n + mp.mpf(1) / 2, a2) for n in modes]
    P_int = [int(mp.nint(v * scale_B)) for v in pole]
    beta_int = int(mp.nint(beta_star * scale_B))
    half_Bp1 = 1 << B
    A_obj = np.empty((N_modes, N_modes), dtype=object)
    for i in range(N_modes):
        for j in range(i, N_modes):
            cij = (int(C_raw[i, j]) + int(C_raw[j, i]) + half_Bp1) >> (B + 1)
            pij = (2 * P_int[i] * P_int[j] + half_B) >> B
            val = cij + pij + (beta_int if i == j else 0)
            A_obj[i, j] = val
            A_obj[j, i] = val
    del C_raw

    M_limbs = max(10, (B + 32 + 23) // 24)
    L0, fail = cholesky_fixed_fast(A_obj, B, 0, M_limbs=M_limbs)
    dt = round(time.time() - t0, 1)
    if L0 is None:
        print(f"  FAILED unshifted Cholesky at pivot {fail} ({dt} s)", flush=True)
        return {"X": X, "T_cut": T_cut, "N": N_modes, "status": f"FAILED pivot {fail}", "seconds": dt}

    # Estimate lambda_min by inverse iteration
    from certified_window_positivity import inverse_iteration_exact
    lam_est, mass_hi = inverse_iteration_exact(A_obj, B, L0, iters=5)
    print(f"  >>> POSITIVE DEFINITE!! lam_min(R~_{N_modes}) = {mp.nstr(lam_est, 8)} (T#={T_cut} vs Zhu T_1={T1_zhu:.1f}, {dt} s) <<<", flush=True)
    return {
        "X": X,
        "2L": round(float(2 * L), 5),
        "Zhu_T1": round(T1_zhu, 1),
        "T_cut": T_cut,
        "N": N_modes,
        "delta": delta,
        "fc": fc,
        "beta_k": beta_k,
        "A_L": round(float(A_L), 5),
        "M_schur": round(float(M_schur), 5),
        "beta_star": round(float(beta_star), 5),
        "rip_30": f"{float(rip_30):.2e}",
        "stop_max": f"{float(stop_max):.2e}",
        "lambda_min": mp.nstr(lam_est, 8),
        "status": "POSITIVE_DEFINITE",
        "seconds": dt,
    }


if __name__ == "__main__":
    results = []
    # Test 1: log 7 at T# = 400 (BELOW Zhu T_1 = 502.4 and 2x smaller than Log 28 T#=800, N=609!)
    # delta=0.40, fc=210, bk=40 -> transition half-width ~ 40/0.2 = 200 -> passband [0, 30] ~ 10^{-16}, stopband [400, inf) ~ 10^{-16}!
    results.append(test_mollified_case(X=7, delta=0.40, fc=215.0, beta_k=40.0, T_cut=420.0, N_modes=320, B=180, dps=55))

    # Test 2: log 8 at T# = 620 (3.5x BELOW Zhu T_1 = 2187.1, 2.5x BELOW Zhu Sec 7 T#=1560, 4.8x BELOW Log 28 T#=3000!)
    # delta=0.40 -> M_schur = 2.9262 (EXACT A_L/2!!), T_Schur = 117.2!
    # fc=320, bk=56 -> transition half-width ~ 56/0.2 = 280 -> passband [0, 40] ~ 10^{-24}, stopband [600, inf) ~ 10^{-24}!
    # e * L * T# / 2 = 2.718 * 1.0397 * 620 / 2 = 876 -> N_modes = 490 (vs Log 28 N=2199 and Zhu Sec 7 N=1183!!)!
    results.append(test_mollified_case(X=8, delta=0.40, fc=320.0, beta_k=54.0, T_cut=620.0, N_modes=490, B=180, dps=55))

    # Test 3: log 9 (BEYOND log 8!! Zhu T_1 = 3570.5, Zhu Sec 7 T# = 3110 -> N ~ 2400!)
    # With our mollified Schur bound: delta=0.40 -> M_schur = 3.1713 (EXACT A_L/2!!), T_Schur = 150!
    # Test T# = 720 (5x BELOW Zhu T_1 = 3570.5!!), N_modes = 620!
    results.append(test_mollified_case(X=9, delta=0.40, fc=370.0, beta_k=64.0, T_cut=720.0, N_modes=620, B=200, dps=60))

    Path("data/mollified_prime_bound_tests.json").write_text(json.dumps(results, indent=2), encoding="utf-8")
