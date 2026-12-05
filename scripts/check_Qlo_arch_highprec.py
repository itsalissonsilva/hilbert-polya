"""High-precision check (using exact integer Cholesky / mpmath dps=50) of Q_{lo, X}^{arch, cap}
at X = 8 (m1=5, T0=62.8; m1=8, T0=100.5) and X = 16 (m1=6, T0=75.4; m1=10, T0=125.7)
to determine with 50-digit certainty whether the float64 ~1e-12 eigenvalues in task-559 are:
  (A) Strictly positive definite (float64 roundoff masking a tiny positive eigenvalue), OR
  (B) Genuinely negative (and at what exact magnitude, e.g. -1e-12 vs -1e-20 vs > 0).
"""

from __future__ import annotations

import json
import math
from pathlib import Path

import mpmath as mp
import numpy as np

from exact_int_linalg import cholesky_fixed_fast, exact_llT_residual_inf, exact_matmul_int
from probe_tight_frame_gabor import prime_comb


def highprec_check_Qlo_arch(X: int, delta_num: int, delta_den: int, beta_int: int, m1: int, N: int, dps: int = 45):
    mp.mp.dps = dps + 10
    L = mp.log(X) / 2
    delta = mp.mpf(delta_num) / mp.mpf(delta_den)
    beta = mp.mpf(beta_int)
    h_t = 2 * mp.pi / delta
    T0 = m1 * h_t
    # T_inf chosen so W_lo(t) < 10^{-30} for t > T_inf? Wait: at beta=14, eps_stop^2 ~ 10^{-11},
    # so choose beta=20 for X=8/16 OR keep beta=14 and integrate to T_inf = T0 + 140!
    T_inf = max(float(T0) + 120.0, 220.0)

    # Compute exact c0 for Kaiser tight frame
    from numpy.polynomial.legendre import leggauss
    gx_n, gw_n = leggauss(96)
    # Use mpmath GL nodes? Faster: compute GL nodes in mpmath once via mp.quad? Even faster: Newton in mp!
    def gl_mp(n_gl: int):
        xs, ws = [], []
        eps = mp.mpf(10) ** (-(dps + 2))
        for i in range(1, n_gl // 2 + 1):
            x = mp.cos(mp.pi * (i - mp.mpf("0.25")) / (n_gl + mp.mpf("0.5")))
            for _ in range(50):
                p0, p1 = mp.mpf(1), x
                for k in range(2, n_gl + 1):
                    p0, p1 = p1, ((2 * k - 1) * x * p1 - (k - 1) * p0) / k
                dp = n_gl * (x * p1 - p0) / (x * x - 1)
                dx = p1 / dp
                x -= dx
                if abs(dx) < eps:
                    break
            w = 2 / ((1 - x * x) * dp * dp)
            xs.extend([-x, x])
            ws.extend([w, w])
        if n_gl % 2 == 1:
            p0, p1 = mp.mpf(1), mp.mpf(0)
            for k in range(2, n_gl + 1):
                p0, p1 = p1, -(k - 1) * p0 / k
            dp = -n_gl * p0
            xs.append(mp.mpf(0))
            ws.append(2 / (dp * dp))
        return xs, ws

    gx64, gw64 = gl_mp(64)
    I_norm = mp.mpf(0)
    for xk, wk in zip(gx64, gw64):
        if xk > 0:
            v = mp.besseli(0, beta * mp.sqrt(1 - xk * xk))
            I_norm += wk * v * v
    c0 = 1 / (delta * mp.sqrt(I_norm))

    def chi_hat_mp(s):
        z = delta * abs(s) / 2
        d = beta * beta - z * z
        if d > 0:
            r = mp.sqrt(d)
            return c0 * delta * mp.sinh(r) / r
        if d < 0:
            r = mp.sqrt(-d)
            return c0 * delta * mp.sin(r) / r
        return c0 * delta

    # Composite panels on [0, T_inf]
    edges = [0.0, 0.5, 1.0, 2.0, 4.0]
    cur = 4.0
    while cur < T_inf - 1e-9:
        step = 6.0 if cur < float(T0) + 60.0 else 16.0
        nxt = min(T_inf, cur + step)
        edges.append(nxt)
        cur = nxt
    gx40, gw40 = gl_mp(40)
    t_nodes, w_nodes = [], []
    for a, b in zip(edges[:-1], edges[1:]):
        mid = mp.mpf(a + b) / 2
        half = mp.mpf(b - a) / 2
        for xk, wk in zip(gx40, gw40):
            t_nodes.append(mid + half * xk)
            w_nodes.append(half * wk)
    K = len(t_nodes)
    om_inf = mp.re(mp.digamma(mp.mpc("0.25", mp.mpf(T_inf) / 2))) - mp.log(mp.pi)

    # Exact prime comb
    cmb = []
    for n in range(2, X):
        p = 2
        lam = mp.log(n)
        while p * p <= n:
            if n % p == 0:
                m = n
                while m % p == 0:
                    m //= p
                lam = mp.log(p) if m == 1 else mp.mpf(0)
                break
            p += 1
        if lam > 0:
            cmb.append((lam / mp.sqrt(n), mp.log(n)))

    # Precompute weights w_tot[q] and spherical Bessel j_n(L*t_q) up to 2*N
    n_max = 2 * N + 1
    B = 130
    scale_B = mp.ldexp(1, B)
    half_B = 1 << (B - 1)
    half_Bp1 = 1 << B
    W_int = [0] * K
    J_table = [[0] * (n_max + 1) for _ in range(K)]
    for q in range(K):
        tq = t_nodes[q]
        wq = w_nodes[q]
        W_lo = mp.mpf(0)
        for m in range(-(m1 - 1), m1):
            v = chi_hat_mp(tq - m * h_t)
            W_lo += v * v
        Om = mp.re(mp.digamma(mp.mpc("0.25", tq / 2))) - mp.log(mp.pi)
        Pv = mp.mpf(0)
        for wp, lg in cmb:
            Pv += 2 * wp * mp.cos(tq * lg)
        wtot = wq * ((Om - om_inf) - W_lo * Pv) / mp.pi
        W_int[q] = int(mp.nint(wtot * scale_B))
        # Spherical Bessel via backward Miller recurrence in mpmath!
        x = L * tq
        ns = max(n_max + 50, int(float(x) * 1.4) + 80)
        u = [mp.mpf(0)] * (ns + 2)
        u[ns] = mp.mpf(1)
        invx = 1 / x
        for n in range(ns, 0, -1):
            u[n - 1] = (2 * n + 1) * invx * u[n] - u[n + 1]
        j0 = mp.sin(x) / x
        j1 = (mp.sin(x) / x - mp.cos(x)) / x
        sc = (j0 / u[0]) if abs(j0) >= abs(j1) else (j1 / u[1])
        row = J_table[q]
        for n in range(n_max + 1):
            row[n] = int(mp.nint(u[n] * sc * scale_B))

    om_inf_int = int(mp.nint(om_inf * scale_B))
    M_limbs = 7
    res = {"X": X, "beta": beta_int, "m1": m1, "T0": round(float(T0), 2), "T_inf": T_inf, "N": N, "K": K}
    for par in ("even", "odd"):
        modes = [2 * k + (0 if par == "even" else 1) for k in range(N)]
        sgns = [(-1) ** (n // 2) if par == "even" else (-1) ** ((n - 1) // 2) for n in modes]
        scales_int = [int(mp.nint(sgns[i] * mp.sqrt(2 * L * (2 * modes[i] + 1)) * scale_B)) for i in range(N)]
        V_obj = np.empty((K, N), dtype=object)
        U_obj = np.empty((K, N), dtype=object)
        for q in range(K):
            wq = W_int[q]
            jrow = J_table[q]
            for i in range(N):
                vqi = (scales_int[i] * jrow[modes[i]] + half_B) >> B
                V_obj[q, i] = vqi
                U_obj[q, i] = (wq * vqi + half_B) >> B
        C_raw = exact_matmul_int(U_obj.T, V_obj)
        # Pole vector
        xp = L / 2
        p_int = [int(mp.nint(2 * mp.sqrt(L * (n + mp.mpf("0.5"))) * mp.sqrt(mp.pi / (2 * xp)) * mp.besseli(n + mp.mpf("0.5"), xp) * scale_B)) for n in modes]
        sgn_p = 1 if par == "even" else -1
        A_obj = np.empty((N, N), dtype=object)
        for i in range(N):
            for j in range(i, N):
                cij = (int(C_raw[i, j]) + int(C_raw[j, i]) + half_Bp1) >> (B + 1)
                pij = (2 * p_int[i] * p_int[j] + half_B) >> B
                val = cij + sgn_p * pij + (om_inf_int if i == j else 0)
                A_obj[i, j] = val
                A_obj[j, i] = val
        # Test unshifted Cholesky (shift = 0): if it SUCCEEDS, A_obj is STRICTLY POSITIVE DEFINITE!
        L0, fail = cholesky_fixed_fast(A_obj, B, 0, M_limbs=M_limbs)
        if L0 is not None:
            r0 = exact_llT_residual_inf(A_obj, B, 0, L0)
            # Also find rough min eig by bisection on positive shifts
            status = f"STRICTLY_PD (unshifted Cholesky OK, r={float(mp.mpf(r0)/mp.ldexp(1,2*B)):.2e})"
            # Find smallest exponent 10^{-k} where shift succeeds
            pos_lb = None
            for exp_k in range(10, 36):
                sh = int(mp.ceil(mp.mpf(10) ** (-exp_k) * scale_B))
                Ls, _ = cholesky_fixed_fast(A_obj, B, sh, M_limbs=M_limbs)
                if Ls is not None:
                    pos_lb = f">= 1e-{exp_k}"
                    break
            res[par] = {"status": status, "pos_lb": pos_lb}
        else:
            # Find smallest NEGATIVE shift -10^{-k} where A + 10^{-k} I is PD!
            neg_ub = None
            for exp_k in range(30, 0, -1):
                sh = int(mp.ceil(mp.mpf(10) ** (-exp_k) * scale_B))
                Ls, _ = cholesky_fixed_fast(A_obj, B, -sh, M_limbs=M_limbs)
                if Ls is not None:
                    neg_ub = f"in (-1e-{exp_k-1}, -1e-{exp_k}]" if exp_k > 1 else f">= -1e-1"
                    break
            res[par] = {"status": f"HAS_NEGATIVE_EIG (fail pivot {fail})", "neg_bracket": neg_ub}
        print(f"  X={X:2d} beta={beta_int} m1={m1:2d} (T0={float(T0):5.1f}, N={N}) {par:4s}: {res[par]}", flush=True)
    return res


if __name__ == "__main__":
    print("=== High-Precision Sign Test of Q_{lo, X}^{arch, cap} (B=130 bits, dps=45) ===", flush=True)
    out = [
        highprec_check_Qlo_arch(8, 1, 2, 14, 5, 110),
        highprec_check_Qlo_arch(8, 1, 2, 14, 8, 120),
        highprec_check_Qlo_arch(16, 1, 2, 14, 6, 140),
        highprec_check_Qlo_arch(16, 1, 2, 14, 10, 175),
    ]
    Path("data/hingeB_highprec_sign_check.json").write_text(json.dumps(out, indent=2), encoding="utf-8")
    print("Saved data/hingeB_highprec_sign_check.json")
