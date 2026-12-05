"""High-precision test of the NEW mollified high-pass prime-compression continuum lower bound:
  Q(f) >= Q~_{L,delta}(f) := (+-)2(pole)^2 + (1/2pi) int Psi~_{L,delta}(t) |f^(t)|^2 dt,
  Psi~_{L,delta}(t) = Omega(t) - (2 psi^(t) - psi^(t)^2) P_L(t) - M_{L,delta} (1 - psi^(t))^2,
where psi is a real even Kaiser-sinc filter supported in [-delta/2, delta/2] and
M_{L,delta} = M^{Schur}_{L,delta} >= ||P_L||_{L^2(-L-delta/2, L+delta/2)} is a RIGOROUSLY PROVED
analytic upper bound (pure unweighted Schur test!).

Tests at:
  1. 2L = log 7 (L = 0.9730, A_L = 4.3815, Zhu T_1 = 502.4):
     Schur bound on [-L-delta/2, L+delta/2] with delta=0.40 is M_Schur = A_L/2 = 2.1907!
     T_Schur = 2 pi exp(2.1907) = 56.2! Test T# = 320 (vs Zhu T# = 800)!
  2. 2L = log 8 (L = 1.0397, A_L = 5.8525, Zhu T_1 = 2187.1):
     Schur bound with delta=0.40 is M_Schur = A_L/2 = 2.9262 (since L + 0.2 = 1.24 < log 2 + log 3 = 1.79? Check exact Schur!)
     T_Schur = 2 pi exp(2.9262) = 117.2! Test T# = 520 (vs Zhu T# = 3000, Zhu Sec 7 T# = 1560)!
"""

from __future__ import annotations

import math
import time

import mpmath as mp
import numpy as np
from numpy.polynomial.legendre import leggauss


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
    """Exact unweighted Schur upper bound on ||P_L||_{L^2(-L-delta/2, L+delta/2)}."""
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
    """Standard n-point Gauss-Legendre nodes/weights on [-1, 1] in mpmath."""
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


def make_kaiser_sinc_mp(delta, fc, beta_k, n_quad=80):
    """High-precision Kaiser-sinc filter psi(u) on [-delta/2, delta/2], normalized so psi^(0) = 1."""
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


def check_mollified(X: int, delta: float, fc: float, beta_k: float, T_cut: float, N_modes: int, dps: int = 50):
    t0 = time.time()
    mp.mp.dps = dps
    L = mp.log(X) / 2
    cmb = comb_mp(X)
    A_L = 2 * mp.fsum(w for _, w, _ in cmb)
    M_schur = exact_schur_mp(L, mp.mpf(delta), cmb)
    psi_hat = make_kaiser_sinc_mp(mp.mpf(delta), mp.mpf(fc), mp.mpf(beta_k), n_quad=96)

    # Check flatness on [0, 40] and stopband on [T_cut, T_cut + 200]
    rip_20 = max(abs(1 - psi_hat(mp.mpf(t))) for t in [0, 5, 10, 14.13, 21.02, 25.01, 30.42])
    rip_50 = max(abs(1 - psi_hat(mp.mpf(t))) for t in [35, 40, 45, 50])
    stop_max = max(abs(psi_hat(mp.mpf(t))) for t in np.linspace(T_cut, T_cut + 300, 120))
    # Tail lower bound on Psi~(t) for t >= T_cut:
    # log(T_cut/(2pi)) - 1/T_cut - M_schur*(1 + stop)^2 - (2*stop + stop^2)*A_L
    beta_star = mp.log(T_cut / (2 * mp.pi)) - mp.mpf(1) / T_cut - M_schur * (1 + stop_max) ** 2 - (2 * stop_max + stop_max ** 2) * A_L
    print(
        f"X={X} (2L={float(2*L):.4f}): A_L={float(A_L):.4f}, M_schur(d={delta})={float(M_schur):.4f}, "
        f"T#={T_cut}, beta*={float(beta_star):.4f}, max|1-psi^|[0,30]={float(rip_20):.2e}, "
        f"[35,50]={float(rip_50):.2e}, stop_max={float(stop_max):.2e}",
        flush=True,
    )
    if beta_star <= 0:
        print("  beta* <= 0, skipping matrix assembly.")
        return

    # Panels on [0, T_cut]
    edges = [mp.mpf(x) for x in np.linspace(0, 4, 9)] + [mp.mpf(x) for x in np.linspace(4, T_cut, max(12, int(T_cut / 20)))[1:]]
    n_gl = 48
    raw_gl = gl_nodes_mp(n_gl)
    modes = [2 * k for k in range(N_modes)]
    C = [[mp.mpf(0)] * N_modes for _ in range(N_modes)]
    pts_n = 0
    for a, b in zip(edges[:-1], edges[1:]):
        c = (a + b) / 2
        h = (b - a) / 2
        for xg, wg in raw_gl:
            t = c + h * xg
            pts_n += 1
            om = mp.re(mp.digamma(mp.mpf(1) / 4 + 0.5j * t)) - mp.log(mp.pi)
            Pl = 2 * mp.fsum(w * mp.cos(t * lg) for _, w, lg in cmb)
            ph = psi_hat(t)
            wt_sym = om - (2 * ph - ph * ph) * Pl - M_schur * (1 - ph) ** 2 - beta_star
            W = h * wg * wt_sym / mp.pi
            # Spherical Bessel j_0..j_{2*N-2}(t*L) via backward recurrence in mpmath
            x = t * L
            nmax = modes[-1]
            ns = int(max(nmax + 40, float(x) + 80))
            J = [mp.mpf(0)] * (ns + 2)
            J[ns] = mp.mpf(1)
            invx = 1 / x
            for n in range(ns, 0, -1):
                J[n - 1] = (2 * n + 1) * invx * J[n] - J[n + 1]
            s_x, c_x = mp.sin(x), mp.cos(x)
            j0, j1 = s_x / x, (s_x / x - c_x) / x
            sc = (j0 / J[0]) if abs(j0) >= abs(j1) else (j1 / J[1])
            v = [((-1) ** (n // 2)) * 2 * mp.sqrt(L * (n + mp.mpf(1) / 2)) * J[n] * sc for n in modes]
            for i in range(N_modes):
                wvi = W * v[i]
                for j in range(i, N_modes):
                    C[i][j] += wvi * v[j]
    # Symmetrize + pole + beta* I
    a2 = L / 2
    pole = [2 * mp.sqrt(L * (n + mp.mpf(1) / 2)) * mp.sqrt(mp.pi / (2 * a2)) * mp.besseli(n + mp.mpf(1) / 2, a2) for n in modes]
    R = mp.matrix(N_modes, N_modes)
    for i in range(N_modes):
        for j in range(i, N_modes):
            val = C[i][j] + 2 * pole[i] * pole[j] + (beta_star if i == j else 0)
            R[i, j] = val
            R[j, i] = val
    # Check Cholesky / smallest eigenvalue!
    try:
        Lch = mp.cholesky(R)
        # Estimate lambda_min by 4 steps of inverse iteration
        rng = np.random.default_rng(1)
        x_v = mp.matrix([mp.mpf(float(v)) for v in rng.standard_normal(N_modes)])
        for _ in range(5):
            y_v = mp.cholesky_solve(Lch, x_v)
            x_v = y_v / mp.norm(y_v)
        lam_min = (x_v.T * R * x_v)[0]
        print(f"  >>> POSITIVE DEFINITE!! lambda_min(R~_{N_modes}) = {mp.nstr(lam_min, 8)} (K={pts_n}, {time.time()-t0:.1f} s) <<<", flush=True)
    except ValueError:
        E, _ = mp.eigsy(R)
        print(f"  NOT PD: min eig = {mp.nstr(min(E[i] for i in range(N_modes)), 6)} ({time.time()-t0:.1f} s)", flush=True)


if __name__ == "__main__":
    # Test 1: log 7 at T# = 320 (vs Zhu T1 = 502.4, Log 28 T# = 800, N = 609!)
    # With delta=0.40, fc=160, beta_k=44 -> transition width ~ 44/0.2 = 220 -> passband [0, 50] with e^{-44} ~ 10^{-19}!
    # Wait: at log 7, lam_min ~ 6e-28, so we want (1 - psi^)^2 << 6e-28 -> |1 - psi^| << 2e-14 -> beta_k ~ 38!
    # At T#=320, e*L*T#/2 = 2.718*0.973*320/2 = 423 -> N_modes = 240 (vs Log 28's N=609!)
    check_mollified(X=7, delta=0.40, fc=160.0, beta_k=36.0, T_cut=340.0, N_modes=260, dps=45)
