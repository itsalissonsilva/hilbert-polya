"""Fully audited, rigorous continuum Weil positivity certificate on compact windows [-L, L].

Closes EVERY numerical and analytic gap in Log 28:
- Analytic continuum reduction: self-contained Binet proof of Zhu Lemma 3.1 + complex/parity splitting.
- Symbol-tail certification: rigorous mp.iv interval proof of Psi_L(t) >= beta* for ALL t >= T#
  (combining adaptive mp.iv subdivision on [T#, T_env] with analytic Lemma 3.1 on [T_env, inf)).
- Quadrature error: corrected Trefethen ATAP Theorem 19.3 (including the rho^2 factor missing in Log 28)
  evaluated strictly in mp.iv.
- Quadrature nodes & weights: IVT sign-change bracketing + Legendre MVT derivative bound in mp.iv.
- Digamma & comb weights: self-contained Binet/Euler-Maclaurin digamma in mp.iv (zero black-box digamma).
- Spherical Bessel j_n(t_k L): zero-wrapping Lyapunov + Green's function integer-ball Miller recurrence
  with exact Casoratian + Nicholson truncation bound and mp.iv j_0/j_1 normalization.
- Pole vector p_n: strictly positive power series in mp.iv with explicit geometric tail bound.
- Exact integer matrix assembly: bit-for-bit exact 18-bit chunked BLAS dgemm with rigorously tracked
  rounding bounds (ZERO heuristic e_float allowance!).
- Tail bounds eps_D, eps_B: evaluated strictly in mp.iv.
- Linear algebra check: Numba 240-bit Cholesky witness L verified by bit-for-bit exact integer residual
  r = |(A - shift I) * 2^B - L L^T|_inf.

When parity == "both", the certified quadrature nodes, digamma weights, and spherical Bessel table are
computed ONCE and shared across both parity sectors.
"""

from __future__ import annotations

import argparse
import json
import math
import multiprocessing as mpc
import time
from fractions import Fraction
from pathlib import Path

import mpmath as mp
import numpy as np

from exact_int_linalg import cholesky_fixed_fast, exact_llT_residual_inf, exact_matmul_int
from rigorous_building_blocks import (
    certify_symbol_tail_iv,
    gauss_legendre_certified,
    iv_re_digamma_quarter,
    panel_bound_iv,
    pole_vector_certified,
    sph_bessel_certified_ball,
)


def fnum(x, d=8):
    if hasattr(x, "_mpi_"):
        x = mp.mpf(x._mpi_[0])
    return mp.nstr(mp.mpf(x), d)


def iv_from_mpi(mpi_tuple):
    v = mp.iv.mpf(0)
    v._mpi_ = mpi_tuple
    return v


def mangoldt_int(n: int) -> int:
    p = 2
    while p * p <= n:
        if n % p == 0:
            m = n
            while m % p == 0:
                m //= p
            return p if m == 1 else 0
        p += 1
    return n


def comb_iv(twoL_iv):
    out = []
    n = 2
    while True:
        ln_iv = mp.iv.log(n)
        if ln_iv.a >= twoL_iv.b:
            break
        if ln_iv.b < twoL_iv.a:
            p = mangoldt_int(n)
            if p:
                out.append((n, mp.iv.mpf(2) * mp.iv.log(p) / mp.iv.sqrt(n), ln_iv))
        else:
            assert abs(float(ln_iv.a) - float(twoL_iv.a)) < 1e-12, f"Ambiguous comb boundary at n={n}"
        n += 1
    return out


def make_panels_iv(T_iv, L_iv, A_iv, beta_iv, nu_max: float, target_err: float, hmax: float = 15.0, rho_B: float = 2.0):
    pans = []
    a = 0.0
    T_f = float(T_iv.b)
    target_mp = mp.mpf(target_err)
    rho_B_iv = mp.iv.mpf(rho_B)
    while a < min(4.0, T_f) - 1e-12:
        b = min(a + 0.25, 4.0, T_f)
        h = (b - a) / 2.0
        Be = 0.4
        rho = (Be + math.sqrt(Be * Be + h * h)) / h
        a_iv, b_iv, rho_iv = mp.iv.mpf(a), mp.iv.mpf(b), mp.iv.mpf(rho)
        n = 8
        while True:
            eb = panel_bound_iv(a_iv, b_iv, rho_iv, n, L_iv, A_iv, beta_iv, nu_max)
            if eb <= target_mp:
                break
            n += 1
        pans.append((a, b, n, rho, eb))
        a = b
    while a < T_f - 1e-12:
        h = min(hmax, 4.0 * (a - 1.0))
        if a + 2.0 * h >= T_f - 1e-9:
            h = (T_f - a) / 2.0
        b = min(a + 2.0 * h, T_f)
        a_iv, b_iv = mp.iv.mpf(a), mp.iv.mpf(b)
        n = 8
        while True:
            eb = panel_bound_iv(a_iv, b_iv, rho_B_iv, n, L_iv, A_iv, beta_iv, nu_max)
            if eb <= target_mp:
                break
            n += 1
        pans.append((a, b, n, rho_B, eb))
        a = b
    return pans


def tail_bounds_iv(L_iv, T_iv, A_iv, beta_iv, N: int, parity: str, pole_iv):
    x_iv = T_iv * L_iv
    MPsi_iv = (
        mp.iv.log(mp.iv.mpf(5) / 4 + T_iv / 2)
        + mp.iv.pi / 2
        + mp.iv.mpf(7) / 12
        + 4
        + mp.iv.log(mp.iv.pi)
        + abs(beta_iv)
        + A_iv
    )
    first = 2 * N if parity == "even" else 2 * N + 1

    def _robbins_log_df_lb(n: int):
        if n == 0:
            return mp.iv.mpf(0)
        k1 = mp.iv.mpf(2 * n + 1)
        k2 = mp.iv.mpf(n)
        lb_k1 = mp.iv.log(2 * mp.iv.pi * k1) / 2 + k1 * (mp.iv.log(k1) - 1) + mp.iv.mpf(1) / (12 * (2 * n + 1) + 1)
        ub_k2 = mp.iv.log(2 * mp.iv.pi * k2) / 2 + k2 * (mp.iv.log(k2) - 1) + mp.iv.mpf(1) / (12 * n)
        return lb_k1 - k2 * mp.iv.log(2) - ub_k2

    def bn_ub(n: int):
        log_ratio = n * mp.iv.log(x_iv) - _robbins_log_df_lb(n)
        j_ub = mp.iv.mpf(1) if log_ratio.b >= 0 else mp.iv.exp(log_ratio)
        return (2 * mp.iv.sqrt(L_iv * (mp.iv.mpf(n) + mp.iv.mpf(1) / 2)) * j_ub).b

    def Pn_ub(n: int):
        log_ratio = n * mp.iv.log(L_iv / 2) - _robbins_log_df_lb(n)
        ex_h = mp.iv.exp(L_iv / 2)
        cosh_h = (ex_h + mp.iv.mpf(1) / ex_h) / 2
        return (2 * mp.iv.sqrt(L_iv * (mp.iv.mpf(n) + mp.iv.mpf(1) / 2)) * mp.iv.exp(log_ratio) * cosh_h).b

    Sb = mp.iv.mpf(0)
    SP = mp.iv.mpf(0)
    n = first
    thr = mp.mpf(10) ** (-(mp.iv.dps + 30))
    while True:
        tb = bn_ub(n)
        tp = Pn_ub(n)
        Sb += mp.iv.mpf(tb)
        SP += mp.iv.mpf(tp)
        if n > float(x_iv.b) + 2:
            r_b = (mp.iv.sqrt(mp.iv.mpf(n + 2.5) / mp.iv.mpf(n + 0.5)) * x_iv * x_iv / mp.iv.mpf((2 * n + 3) * (2 * n + 5))).b
            r_p = (mp.iv.sqrt(mp.iv.mpf(n + 2.5) / mp.iv.mpf(n + 0.5)) * (L_iv / 2) ** 2 / mp.iv.mpf((2 * n + 3) * (2 * n + 5))).b
            if r_b < 0.5 and r_p < 0.5 and tb < thr and tp < thr:
                Sb += mp.iv.mpf(tb) * mp.iv.mpf(r_b) / (1 - mp.iv.mpf(r_b))
                SP += mp.iv.mpf(tp) * mp.iv.mpf(r_p) / (1 - mp.iv.mpf(r_p))
                break
        n += 2

    pref = T_iv / mp.iv.pi * MPsi_iv
    b_first = bn_ub(first)
    p_first = Pn_ub(first)
    epsD = (pref * mp.iv.mpf(b_first) * Sb + 2 * mp.iv.mpf(p_first) * SP).b

    lead = [2 * k + (0 if parity == "even" else 1) for k in range(N)]
    s_lead = mp.iv.mpf(0)
    v_lead_max = mp.iv.mpf(0)
    for m in lead:
        vm = 2 * mp.iv.sqrt(L_iv * (mp.iv.mpf(m) + mp.iv.mpf(1) / 2))
        s_lead += vm
        if vm.b > v_lead_max.b:
            v_lead_max = vm

    sp_lead = mp.iv.mpf(0)
    p_lead_max = mp.iv.mpf(0)
    for pv in pole_iv:
        ap = abs(pv)
        sp_lead += ap
        if ap.b > p_lead_max.b:
            p_lead_max = ap

    Binf = pref * mp.iv.mpf(b_first) * s_lead + 2 * mp.iv.mpf(p_first) * sp_lead
    B1 = pref * v_lead_max * Sb + 2 * p_lead_max * SP
    epsB = mp.iv.sqrt(Binf * B1).b
    return epsD, epsB, MPsi_iv.b, b_first


def n_for_target_iv(L_iv, T_iv, A_iv, beta_iv, parity: str, target_log10: int = -55):
    off = 0 if parity == "even" else 1
    N = max(10, int(math.ceil(float(T_iv.b) * float(L_iv.b) * 0.68)))
    target = mp.mpf(10) ** target_log10
    while True:
        modes = [2 * k + off for k in range(N)]
        pole = pole_vector_certified(L_iv, modes)
        eD, eB, _, _ = tail_bounds_iv(L_iv, T_iv, A_iv, beta_iv, N, parity, pole)
        if max(eD, eB) <= target:
            return N, eD, eB
        N += 20


# ---------------------------------------------------------------------------
# Parallel workers (all interval data passed via lossless _mpi_ binary tuples)
# ---------------------------------------------------------------------------
def _gl_worker(args):
    n_gl, dps = args
    xs_iv, ws_iv = gauss_legendre_certified(n_gl, dps=dps)
    return n_gl, [x._mpi_ for x in xs_iv], [w._mpi_ for w in ws_iv]


def _weight_bessel_worker(args):
    """For a batch of quadrature nodes (t_mpi, hwg_mpi), certify BOTH:
    - quadrature weight W_int[k] and exact integer error rad_W[k] (in units of 2^{-B}), AND
    - spherical Bessel j_0..j_nmax(t_k L) as integers (scale 2^B) with exact ball radius R_j[k]!
    """
    (idx_list, node_pairs, L_mpi, beta_mpi, cmb_mpis, nmax, B, G, iv_dps) = args
    mp.iv.dps = iv_dps
    mp.mp.dps = iv_dps + 20
    L_iv = iv_from_mpi(L_mpi)
    beta_iv = iv_from_mpi(beta_mpi)
    cmb_iv_loc = [(iv_from_mpi(cm), iv_from_mpi(lm)) for (cm, lm) in cmb_mpis]
    log_pi_iv = mp.iv.log(mp.iv.pi)
    scale_B = mp.ldexp(1, B)

    W_int_loc = []
    W_rad_loc = []
    J_rows = []
    R_j_loc = []

    for (t_mpi, hwg_mpi) in node_pairs:
        t_iv = iv_from_mpi(t_mpi)
        hwg_iv = iv_from_mpi(hwg_mpi)
        # Rigorous digamma + comb weight
        psi_val = iv_re_digamma_quarter(t_iv, M_shift=50, m_terms=24) - log_pi_iv
        for c_c, lg_c in cmb_iv_loc:
            psi_val -= c_c * mp.iv.cos(t_iv * lg_c)
        W_iv = hwg_iv * (psi_val - beta_iv) / mp.iv.pi
        W_sc = W_iv * scale_B
        w_lo = int(mp.floor(W_sc.a))
        w_hi = int(mp.ceil(W_sc.b))
        w_mid = (w_lo + w_hi) >> 1
        w_rad = max(w_mid - w_lo, w_hi - w_mid)
        W_int_loc.append(w_mid)
        W_rad_loc.append(w_rad)

        # Rigorous spherical Bessel ball
        x_iv = t_iv * L_iv
        Jout, R_j = sph_bessel_certified_ball(x_iv, nmax, B, G)
        J_rows.append(Jout)
        R_j_loc.append(R_j)

    return idx_list, W_int_loc, W_rad_loc, J_rows, R_j_loc


def inverse_iteration_exact(A_obj: np.ndarray, B: int, L_obj: np.ndarray, iters: int = 5):
    N = A_obj.shape[0]
    rng = np.random.default_rng(1)
    x = [int(v) for v in rng.integers(-(1 << 40), 1 << 40, N)]
    S = 64
    L_rows = [[int(L_obj[i, j]) for j in range(i + 1)] for i in range(N)]
    for _ in range(iters):
        y = [0] * N
        for i in range(N):
            s = x[i] << (B + S)
            row = L_rows[i]
            for j in range(i):
                s -= row[j] * y[j]
            y[i] = s // row[i]
        z = [0] * N
        for i in range(N - 1, -1, -1):
            s = y[i] << B
            for j in range(i + 1, N):
                s -= L_rows[j][i] * z[j]
            z[i] = s // L_rows[i][i]
        zfull = z
        m = max(abs(v) for v in z)
        sh = m.bit_length() - 60
        x = [(v >> sh) if sh > 0 else (v << -sh) for v in z]

    Az = [0] * N
    for i in range(N):
        s = 0
        for j in range(N):
            s += int(A_obj[i, j]) * zfull[j]
        Az[i] = s
    num = sum(zfull[i] * Az[i] for i in range(N))
    den = sum(zfull[i] * zfull[i] for i in range(N))
    lam_est = mp.mpf(num) / (mp.mpf(2) ** B * mp.mpf(den))
    mass_hi = sum(zfull[i] * zfull[i] for i in range(N // 2, N)) / mp.mpf(den)
    return lam_est, mass_hi


def certify_window_sectors(
    X: float | None = None,
    L_str: str | None = None,
    parities: list[str] = ["even", "odd"],
    T_sharp: float = 200.0,
    beta_str: str | None = None,
    N_override: int | None = None,
    dps: int = 60,
    bits: int = 200,
    workers: int = 4,
    hmax: float = 15.0,
    verbose: bool = True,
):
    t_start = time.time()
    mp.mp.dps = dps + 20
    mp.iv.dps = dps + 10
    B = bits
    G = bits + 60
    scale_B = mp.ldexp(1, B)

    if L_str is not None:
        if "/" in L_str:
            p, q = L_str.split("/")
            L_iv = mp.iv.mpf(int(p)) / mp.iv.mpf(int(q))
        else:
            fr = Fraction(L_str)
            L_iv = mp.iv.mpf(fr.numerator) / mp.iv.mpf(fr.denominator)
    else:
        assert X is not None
        X_int = int(round(X))
        assert abs(X - X_int) < 1e-12
        L_iv = mp.iv.log(X_int) / 2

    twoL_iv = 2 * L_iv
    T_iv = mp.iv.mpf(T_sharp)
    cmb = comb_iv(twoL_iv)
    A_iv = mp.iv.mpf(0)
    for _, c_iv, _ in cmb:
        A_iv += c_iv

    if beta_str is not None:
        fr = Fraction(beta_str)
        beta_iv = mp.iv.mpf(fr.numerator) / mp.iv.mpf(fr.denominator)
    else:
        beta_raw = mp.iv.log(T_iv / (2 * mp.iv.pi)) - mp.iv.mpf(1) / T_iv - A_iv
        assert beta_raw.a > 0, f"Analytic beta* <= 0 ({beta_raw}); pass --beta for Zhu Sec 7"
        beta_iv = mp.iv.mpf(beta_raw.a)

    # [1] Symbol tail certification (shared across parities)
    tail_cert = certify_symbol_tail_iv(T_sharp, beta_iv, cmb, A_iv, dps=35)
    assert tail_cert["certified"]
    if verbose:
        print(
            f"[1] Symbol tail certified: Psi_L(t) >= {fnum(beta_iv.a, 8)} for ALL t >= {T_sharp:g} "
            f"(T_env={tail_cert['T_env']}, intervals={tail_cert['intervals_checked']}, "
            f"min_margin={tail_cert['min_margin_iv']:.3e}, {tail_cert['seconds']} s)",
            flush=True,
        )

    # Determine N for each parity
    N_by_par = {}
    for par in parities:
        if N_override is not None:
            N_by_par[par] = N_override
        else:
            N_by_par[par], _, _ = n_for_target_iv(L_iv, T_iv, A_iv, beta_iv, par, target_log10=-55)
    max_order = max((2 * N_by_par[p] - (2 if p == "even" else 1)) for p in parities)
    nu_max_shared = max_order + 0.5

    # [2] Panels with CORRECTED Trefethen ATAP Thm 19.3 bound in mp.iv
    t_p0 = time.time()
    target_panel_err = 10.0 ** (-(dps - 5))
    pans = make_panels_iv(T_iv, L_iv, A_iv, beta_iv, nu_max_shared, target_panel_err, hmax=hmax)
    eQ_iv = mp.iv.mpf(0)
    for p in pans:
        eQ_iv += mp.iv.mpf(p[4])
    eQ_ub = (eQ_iv / mp.iv.pi).b

    # Certify unique Gauss-Legendre orders in parallel
    unique_ns = sorted(set(p[2] for p in pans))
    gl_jobs = [(n_gl, dps + 8) for n_gl in unique_ns]
    if workers > 1 and len(gl_jobs) > 1:
        with mpc.get_context("spawn").Pool(min(workers, len(gl_jobs))) as pool:
            gl_res = pool.map(_gl_worker, gl_jobs)
    else:
        gl_res = [_gl_worker(j) for j in gl_jobs]
    gl_cache = {n_gl: ([iv_from_mpi(m) for m in xs_m], [iv_from_mpi(m) for m in ws_m]) for n_gl, xs_m, ws_m in gl_res}

    node_pairs = []
    for (a, b, n_gl, _, _) in pans:
        xs_iv, ws_iv = gl_cache[n_gl]
        a_iv, b_iv = mp.iv.mpf(a), mp.iv.mpf(b)
        c_iv = (a_iv + b_iv) / 2
        h_iv = (b_iv - a_iv) / 2
        for xg, wg in zip(xs_iv, ws_iv):
            t_iv = c_iv + h_iv * xg
            hwg_iv = h_iv * wg
            node_pairs.append((t_iv._mpi_, hwg_iv._mpi_))
    K = len(node_pairs)
    t_p1 = time.time()
    if verbose:
        print(
            f"[2] Panels & GL nodes certified: K={K}, panels={len(pans)}, max_n_gl={max(unique_ns)}, "
            f"eQ={fnum(eQ_ub, 3)} ({t_p1 - t_p0:.1f} s)",
            flush=True,
        )

    # [3] Certify ALL weights W_k AND spherical Bessel table J[k, 0..max_order] in parallel ONCE!
    t_wb0 = time.time()
    cmb_mpis = [(c_iv._mpi_, lg_iv._mpi_) for (_, c_iv, lg_iv) in cmb]
    chunk_sz = max(1, (K + workers - 1) // workers)
    wb_jobs = []
    for w_i in range(workers):
        lo = w_i * chunk_sz
        hi = min(K, lo + chunk_sz)
        if lo < hi:
            wb_jobs.append(
                (list(range(lo, hi)), node_pairs[lo:hi], L_iv._mpi_, beta_iv._mpi_, cmb_mpis, max_order, B, G, dps + 10)
            )
    if workers > 1 and len(wb_jobs) > 1:
        with mpc.get_context("spawn").Pool(len(wb_jobs)) as pool:
            wb_res = pool.map(_weight_bessel_worker, wb_jobs)
    else:
        wb_res = [_weight_bessel_worker(j) for j in wb_jobs]

    W_int = [0] * K
    W_rad = [0] * K
    J_table = [None] * K
    R_j_all = [0] * K
    for idxs, wl, wr, jr, rj in wb_res:
        for loc_i, k_idx in enumerate(idxs):
            W_int[k_idx] = wl[loc_i]
            W_rad[k_idx] = wr[loc_i]
            J_table[k_idx] = jr[loc_i]
            R_j_all[k_idx] = rj[loc_i]

    t_wb1 = time.time()
    max_j_ulp = max(R_j_all)
    max_w_ulp = max(W_rad)
    if verbose:
        print(
            f"[3] Shared weights + Bessel table certified: max_w_ulp={max_w_ulp}, max_j_ulp={max_j_ulp} "
            f"(units of 2^-{B}) ({t_wb1 - t_wb0:.1f} s)",
            flush=True,
        )

    # Certify beta_int once
    beta_s = beta_iv * scale_B
    b_lo_i = int(mp.floor(beta_s.a))
    b_hi_i = int(mp.ceil(beta_s.b))
    beta_int = (b_lo_i + b_hi_i) >> 1
    delta_beta = (mp.iv.mpf(max(beta_int - b_lo_i, b_hi_i - beta_int)) / scale_B).b

    results = {}
    grain_iv = mp.iv.mpf(1) / scale_B
    CSH = B + 32
    scale_CSH = mp.ldexp(1, CSH)
    mask_CSH = (1 << CSH) - 1
    half_B = 1 << (B - 1)
    half_Bp1 = 1 << B

    for par in parities:
        t_s0 = time.time()
        N = N_by_par[par]
        modes = [2 * k + (0 if par == "even" else 1) for k in range(N)]
        sgn = (lambda n: (-1) ** (n // 2)) if par == "even" else (lambda n: (-1) ** ((n - 1) // 2))

        # Pole vector & tail bounds
        pole_iv = pole_vector_certified(L_iv, modes)
        epsD, epsB, MPsi_ub, b_first = tail_bounds_iv(L_iv, T_iv, A_iv, beta_iv, N, par, pole_iv)

        # Mode normalization coefficients c_n at scale 2^{B+32}
        coef_mid, coef_rad = [], []
        Vmax_iv = mp.iv.mpf(0)
        for n in modes:
            cn_iv = mp.iv.mpf(sgn(n)) * 2 * mp.iv.sqrt(L_iv * (mp.iv.mpf(n) + mp.iv.mpf(1) / 2))
            if abs(cn_iv).b > Vmax_iv.b:
                Vmax_iv = abs(cn_iv)
            cs = cn_iv * scale_CSH
            lo_i = int(mp.floor(cs.a))
            hi_i = int(mp.ceil(cs.b))
            mid_i = (lo_i + hi_i) >> 1
            coef_mid.append(mid_i)
            coef_rad.append(max(mid_i - lo_i, hi_i - mid_i))

        # Build V_obj (K x N) and U_obj (K x N) and track exact per-row dV_k!
        V_obj = np.empty((K, N), dtype=object)
        U_obj = np.empty((K, N), dtype=object)
        delta_V_row = [mp.mpf(0)] * K
        for k_idx in range(K):
            Jrow = J_table[k_idx]
            Rj = R_j_all[k_idx]
            wk = W_int[k_idx]
            row_max_err = 0
            for m_i, (n, cmid, crad) in enumerate(zip(modes, coef_mid, coef_rad)):
                jn = Jrow[n]
                v_ij = (jn * cmid) >> CSH
                V_obj[k_idx, m_i] = v_ij
                U_obj[k_idx, m_i] = (wk * v_ij + half_B) >> B
                err_num = Rj * (abs(cmid) + crad) + abs(jn) * crad
                err_ulp = ((err_num + mask_CSH) >> CSH) + 1
                if err_ulp > row_max_err:
                    row_max_err = err_ulp
            delta_V_row[k_idx] = (mp.iv.mpf(row_max_err) / scale_B).b

        t_m0 = time.time()
        C_raw = exact_matmul_int(U_obj.T, V_obj)
        del U_obj, V_obj

        sgn_pole = 1 if par == "even" else -1
        P_int = []
        delta_P = []
        max_p_ub = mp.iv.mpf(0)
        for pv in pole_iv:
            if abs(pv).b > max_p_ub.b:
                max_p_ub = abs(pv)
            ps = pv * scale_B
            lo_i = int(mp.floor(ps.a))
            hi_i = int(mp.ceil(ps.b))
            mid_i = (lo_i + hi_i) >> 1
            P_int.append(mid_i)
            delta_P.append((mp.iv.mpf(max(mid_i - lo_i, hi_i - mid_i)) / scale_B).b)

        A_obj = np.empty((N, N), dtype=object)
        for i in range(N):
            for j in range(i, N):
                cij = (int(C_raw[i, j]) + int(C_raw[j, i]) + half_Bp1) >> (B + 1)
                pij = (2 * P_int[i] * P_int[j] + half_B) >> B
                val = cij + sgn_pole * pij + (beta_int if i == j else 0)
                A_obj[i, j] = val
                A_obj[j, i] = val
        del C_raw
        t_m1 = time.time()

        # Rigorous entrywise error propagation (ZERO heuristics!)
        err_quad_sum = mp.iv.mpf(0)
        for k_idx in range(K):
            dWk = mp.iv.mpf(W_rad[k_idx]) * grain_iv
            dVk = mp.iv.mpf(delta_V_row[k_idx])
            Wk_ub = mp.iv.mpf(abs(W_int[k_idx])) * grain_iv
            Vtilde_ub = Vmax_iv + dVk
            t1 = dWk * (Vmax_iv ** 2) + Wk_ub * dVk * (Vmax_iv + Vtilde_ub)
            t2 = (grain_iv / 2) * Vtilde_ub
            err_quad_sum += t1 + t2
        dP_max = mp.iv.mpf(max(delta_P))
        err_pole = 2 * dP_max * (2 * max_p_ub + dP_max) + grain_iv / 2
        err_entry_ub = (mp.iv.mpf(eQ_ub) + err_quad_sum + grain_iv / 2 + err_pole + mp.iv.mpf(delta_beta)).b
        c_err = (mp.iv.mpf(N) * mp.iv.mpf(err_entry_ub)).b

        if verbose:
            print(
                f"  [{par}] Assembled N={N} ({t_m1 - t_m0:.1f} s); entry_err={fnum(err_entry_ub, 3)}, "
                f"c_err={fnum(c_err, 3)}, eps_D={fnum(epsD, 3)}, eps_B={fnum(epsB, 3)}",
                flush=True,
            )

        M_limbs = max(10, (B + 32 + 23) // 24)
        t_ch0 = time.time()
        L0, fail = cholesky_fixed_fast(A_obj, B, 0, M_limbs=M_limbs)
        t_ch1 = time.time()
        out = {
            "L": fnum(L_iv.a, 12),
            "2L": fnum(twoL_iv.a, 12),
            "parity": par,
            "T_sharp": T_sharp,
            "beta_star": fnum(beta_iv.a, 10),
            "A_L": fnum(A_iv.b, 10),
            "comb_n": [n for n, _, _ in cmb],
            "symbol_tail_cert": tail_cert,
            "N_modes": N,
            "first_discarded_order": modes[-1] + 2,
            "quadrature_points_K": K,
            "panels": len(pans),
            "dps": dps,
            "bits": B,
            "guard_bits_G": G,
            "max_w_ball_ulp": max_w_ulp,
            "max_bessel_ball_ulp": max_j_ulp,
            "eQ_corrected_ATAP_19_3": fnum(eQ_ub, 4),
            "per_entry_rigorous_enclosure_bound": fnum(err_entry_ub, 4),
            "c_err_operator_norm_bound": fnum(c_err, 4),
            "eps_D_iv": fnum(epsD, 4),
            "eps_B_iv": fnum(epsB, 4),
            "b_first_iv": fnum(b_first, 4),
        }
        if L0 is None:
            out["status"] = f"FAILED unshifted Cholesky at pivot {fail}"
            results[par] = out
            continue

        lam_est, mass_hi = inverse_iteration_exact(A_obj, B, L0, iters=5)
        t_inv = time.time()
        del L0
        if verbose:
            print(
                f"  [{par}] Cholesky ({t_ch1 - t_ch0:.1f} s) + inv_iter ({t_inv - t_ch1:.1f} s): "
                f"lam_est={fnum(lam_est, 8)}, upper_half_mass={fnum(mass_hi, 3)}",
                flush=True,
            )

        certified = False
        for frac in ("0.99", "0.95", "0.9", "0.5", "0.1"):
            lam0 = mp.mpf(frac) * lam_est
            shift_int = int(mp.ceil((mp.iv.mpf(lam0) + mp.iv.mpf(c_err)).b * scale_B))
            lam0_actual = (mp.iv.mpf(shift_int) / scale_B - mp.iv.mpf(c_err)).a
            if lam0_actual <= 0:
                continue
            ts0 = time.time()
            Lc, fail = cholesky_fixed_fast(A_obj, B, shift_int, M_limbs=M_limbs)
            if Lc is None:
                continue
            ts1 = time.time()
            r_int = exact_llT_residual_inf(A_obj, B, shift_int, Lc)
            ts2 = time.time()
            r_ub = (mp.iv.mpf(r_int) / (scale_B * scale_B)).b
            k1 = (mp.iv.mpf(lam0_actual) - mp.iv.mpf(r_ub)).a
            k2 = (beta_iv - mp.iv.mpf(epsD)).a
            kappa_lb = (mp.iv.mpf(min(k1, k2)) - mp.iv.mpf(epsB)).a
            out.update(
                {
                    "status": "CERTIFIED",
                    "lambda_min_rayleigh_upper_bound": fnum(lam_est, 8),
                    "ground_vec_upper_half_mass": fnum(mass_hi, 3),
                    "shift_frac": frac,
                    "lam0_after_c_err": fnum(lam0_actual, 8),
                    "exact_residual_r": fnum(r_ub, 4),
                    "CERTIFIED_kappa_lower_bound": fnum(kappa_lb, 8),
                    "cholesky_sec": round(ts1 - ts0, 1),
                    "exact_residual_sec": round(ts2 - ts1, 1),
                    "sector_seconds": round(time.time() - t_s0, 1),
                    "total_wall_seconds": round(time.time() - t_start, 1),
                }
            )
            if verbose:
                print(
                    f"  [{par}] CERTIFIED! frac={frac}, r={fnum(r_ub, 3)}, "
                    f"Q(f) >= {fnum(kappa_lb, 8)} ||f||_2^2 (sector {out['sector_seconds']} s)",
                    flush=True,
                )
            certified = True
            break
        if not certified:
            out["status"] = "FAILED at all shifts"
        results[par] = out

    return results


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--X", type=float, default=None)
    ap.add_argument("--L", type=str, default=None)
    ap.add_argument("--T", type=float, required=True)
    ap.add_argument("--beta", type=str, default=None)
    ap.add_argument("--N", type=int, default=None)
    ap.add_argument("--parity", choices=["even", "odd", "both"], default="both")
    ap.add_argument("--dps", type=int, default=60)
    ap.add_argument("--bits", type=int, default=200)
    ap.add_argument("--workers", type=int, default=4)
    ap.add_argument("--hmax", type=float, default=15.0)
    ap.add_argument("--out", type=str, default="data/certified_window_positivity.json")
    ap.add_argument("--key", type=str, default=None)
    args = ap.parse_args()

    out_path = Path(args.out)
    out_path.parent.mkdir(parents=True, exist_ok=True)
    data = json.loads(out_path.read_text(encoding="utf-8")) if out_path.exists() else {}

    parities = ["even", "odd"] if args.parity == "both" else [args.parity]
    res_map = certify_window_sectors(
        X=args.X,
        L_str=args.L,
        parities=parities,
        T_sharp=args.T,
        beta_str=args.beta,
        N_override=args.N,
        dps=args.dps,
        bits=args.bits,
        workers=args.workers,
        hmax=args.hmax,
        verbose=True,
    )
    for par, res in res_map.items():
        tag = f"{args.key}_{par}" if args.key else f"2L={res['2L']} {par} T={args.T:g} beta={res['beta_star']} N={res['N_modes']}"
        data[tag] = res
    out_path.write_text(json.dumps(data, indent=2), encoding="utf-8")


if __name__ == "__main__":
    main()
