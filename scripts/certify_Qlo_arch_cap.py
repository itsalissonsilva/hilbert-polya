"""Rigorous Audited Continuum Lower-Bound Certifier for the Coupled Hinge B Operator Q_{lo, X}^{arch, cap}
(Theorem 16 — Zero Floating-Point Allowances; self-contained mpmath.iv + exact integer BLAS + exact residual).

Certifies unconditionally for EVERY complex-valued f in L^2(-L, L) (via both real even and real odd sectors):
    Q_{lo, X}^{arch, cap}(f, f) >= -eta_X^{lo} ||f||_2^2
(or strictly >= +kappa_X ||f||_2^2 when unshifted Cholesky succeeds and beats E_tail + c_err + r + eps_B!),
where:
    Q_{lo, X}^{arch, cap}(f, f) := 2 |<f, cosh(./2)>|^2 - 2 |<f, sinh(./2)>|^2
                                   + (1/2pi) int_R [ min(Omega(t), Omega(T_inf)) - W_lo(t) P_L(t) ] |f^(t)|^2 dt,
    W_lo(t) := sum_{m = -(m1-1)}^{m1-1} |chi_0^(t - m h_t)|^2   (exact Poisson-summation Kaiser tight frame).

Proof chain (zero gaps, zero float allowances):
  1. Tail |t| > T_inf: bounded unconditionally by Theorem 10's lattice stopband sum
       E_tail = A_L * S_lat(beta, delta * Delta_tail / 2),  Delta_tail = T_inf - (m1 - 1)*h_t > 2*beta/delta.
  2. Finite integral on [-T_inf, T_inf]: composite Gauss-Legendre panels with corrected Trefethen ATAP Thm. 19.3
     enclosure (using |W_lo(z)| <= (2*m1 - 1) * chi_0^(0)^2 * exp(delta * |Im z|) since chi_0 >= 0).
  3. Shared spherical Bessel table via zero-wrapping 3-zone Lyapunov/Green certifier sph_bessel_certified_ball.
  4. Exact Legendre tail bounds eps_D, eps_B via Robbins Stirling + mp.iv geometric tails (as in Log 29).
  5. Exact integer matrix assembly (exact_matmul_int), fixed-point Cholesky (cholesky_fixed_fast), and
     bit-for-bit exact integer residual (exact_llT_residual_inf).
"""

from __future__ import annotations

import argparse
from concurrent.futures import ProcessPoolExecutor
import json
import math
from pathlib import Path
import time

import mpmath as mp
import numpy as np

from certify_gabor_band_X16 import iv_from_mpi, iv_hi_mpf, iv_i0, iv_kaiser_hat, iv_lo_mpf, iv_to_mpi, prime_comb_iv
from exact_int_linalg import cholesky_fixed_fast, exact_llT_residual_inf, exact_matmul_int
from rigorous_building_blocks import (
    gauss_legendre_certified,
    iv_re_digamma_quarter,
    pole_vector_certified,
    psi_bound_iv,
    sph_bessel_certified_ball,
)


def fnum(x, sig: int = 10) -> str:
    if isinstance(x, mp.iv.mpf):
        return mp.nstr(iv_lo_mpf(x), sig)
    return mp.nstr(mp.mpf(x), sig)


def certify_kaiser_c0_and_tail(delta_num: int, delta_den: int, beta_int: int, m1: int, T_inf_val: float, dps: int):
    mp.mp.dps = dps + 25
    mp.iv.dps = dps
    delta_iv = mp.iv.mpf(delta_num) / mp.iv.mpf(delta_den)
    beta_iv = mp.iv.mpf(beta_int)
    ht_iv = 2 * mp.iv.pi / delta_iv
    Tinf_iv = mp.iv.mpf(str(T_inf_val))

    # 4-panel GL enclosure of int_0^1 I_0(beta*sqrt(1-x^2))^2 dx (same as certify_gabor_band_X16.py)
    n_pan_n = 4
    n_gl_n = 76
    rho_n = mp.iv.mpf(3)
    r_arg = beta_iv * mp.iv.sqrt(mp.iv.mpf(313) / mp.iv.mpf(144))
    M_norm_iv = iv_i0(r_arg) ** 2
    h_n = mp.iv.mpf(1) / mp.iv.mpf(2 * n_pan_n)
    eb_pan = iv_hi_mpf(64 * h_n * M_norm_iv * (rho_n ** 2) / (15 * (rho_n ** 2 - 1) * (rho_n ** (2 * n_gl_n))))
    err_norm_ub = iv_hi_mpf(mp.iv.mpf(n_pan_n) * mp.iv.mpf(eb_pan))

    gx, gw = gauss_legendre_certified(n_gl_n, dps=dps)
    I_sum = mp.iv.mpf(0)
    for j in range(n_pan_n):
        a_j = mp.iv.mpf(j) / mp.iv.mpf(n_pan_n)
        b_j = mp.iv.mpf(j + 1) / mp.iv.mpf(n_pan_n)
        mid = (a_j + b_j) / 2
        half = (b_j - a_j) / 2
        for xk, wk in zip(gx, gw):
            x = mid + half * xk
            val = iv_i0(beta_iv * mp.iv.sqrt(1 - x * x))
            I_sum += (half * wk) * (val * val)
    I_norm_iv = mp.iv.mpf([iv_lo_mpf(I_sum - mp.iv.mpf(err_norm_ub)), iv_hi_mpf(I_sum + mp.iv.mpf(err_norm_ub))])
    c0_iv = mp.iv.mpf(1) / (delta_iv * mp.iv.sqrt(I_norm_iv))
    chi0_max_iv = iv_kaiser_hat(mp.iv.mpf(0), c0_iv, delta_iv, beta_iv)

    # Exact Theorem 10 lattice stopband bound for |t| > T_inf:
    # Every |m| < m1 has |t - m*h_t| >= T_inf - (m1 - 1)*h_t =: Delta_tail!
    Delta_tail_iv = Tinf_iv - mp.iv.mpf(m1 - 1) * ht_iv
    a_tail_iv = delta_iv * Delta_tail_iv / 2
    assert iv_lo_mpf(a_tail_iv) > iv_hi_mpf(beta_iv), f"T_inf too small: a_tail={iv_lo_mpf(a_tail_iv)} <= beta={beta_int}"
    S_lat_tail_iv = 2 * ((c0_iv * delta_iv) ** 2) * (
        mp.iv.mpf(1) / (a_tail_iv * a_tail_iv - beta_iv * beta_iv)
        + (mp.iv.mpf(1) / (2 * mp.iv.pi * beta_iv)) * mp.iv.log((a_tail_iv + beta_iv) / (a_tail_iv - beta_iv))
    )
    return {
        "delta_iv": delta_iv,
        "beta_iv": beta_iv,
        "ht_iv": ht_iv,
        "Tinf_iv": Tinf_iv,
        "c0_iv": c0_iv,
        "chi0_max_iv": chi0_max_iv,
        "Delta_tail_iv": Delta_tail_iv,
        "S_lat_tail_iv": S_lat_tail_iv,
    }


def panel_bound_Qlo_iv(a_iv, b_iv, rho_iv, n_gl: int, L_iv, A_iv, om_inf_iv, delta_iv, chi0_max_iv, m1: int, nu_max: int):
    """Corrected ATAP Thm. 19.3 bound for (1/pi) int_a^b [(Omega(t) - om_inf) - W_lo(t) P_L(t)] v_j(t) v_k(t) dt."""
    h_iv = (b_iv - a_iv) / 2
    y_max = h_iv * (rho_iv - mp.iv.mpf(1) / rho_iv) / 2
    x_rad = h_iv * (rho_iv + mp.iv.mpf(1) / rho_iv) / 2
    c_iv = (a_iv + b_iv) / 2
    re_lo = mp.iv.mpf("0.25") - y_max / 2
    re_hi = mp.iv.mpf("0.25") + y_max / 2
    im_lo = mp.iv.mpf(max(mp.mpf(0), iv_lo_mpf(c_iv - x_rad) / 2))
    absw_hi = mp.iv.sqrt(max(abs(re_lo), abs(re_hi)) ** 2 + ((c_iv + x_rad) / 2) ** 2)
    M_psi = mp.iv.mpf(psi_bound_iv(re_lo, re_hi, im_lo, absw_hi))
    M_om = M_psi + mp.iv.log(mp.iv.pi) + abs(om_inf_iv)
    e2Ly = mp.iv.exp(2 * L_iv * y_max)
    cosh2Ly = (e2Ly + mp.iv.mpf(1) / e2Ly) / 2
    # |W_lo(z)| = |sum_{|m|<m1} chi_0^(z - m*h_t)^2| <= (2*m1 - 1) * chi_0^(0)^2 * exp(delta * y_max)
    M_Wlo = mp.iv.mpf(2 * m1 - 1) * (chi0_max_iv ** 2) * mp.iv.exp(delta_iv * y_max)
    M_sym = M_om + M_Wlo * A_iv * cosh2Ly
    M_vv = 2 * L_iv * mp.iv.mpf(2 * nu_max + 1) * e2Ly / mp.iv.pi
    M_tot = M_sym * M_vv
    return iv_hi_mpf(64 * h_iv * M_tot * (rho_iv ** 2) / (15 * (rho_iv ** 2 - 1) * (rho_iv ** (2 * n_gl))))


def build_panels_Qlo(Tinf_iv, L_iv, A_iv, om_inf_iv, delta_iv, chi0_max_iv, m1: int, nu_max: int, target_err: str, hmax: float = 2.5):
    """Build composite GL panels on [0, T_inf] using optimal rho=2.0 on [4, T_inf] and
    quantizing n_gl to multiples of 8 so gauss_legendre_certified is only called a few times."""
    pans = []
    a = 0.0
    T_f = float(iv_hi_mpf(Tinf_iv))
    target_mp = mp.mpf(target_err)
    rho_B = 2.0
    rho_B_iv = mp.iv.mpf("2")

    def _find_n_gl(a_iv, b_iv, rho_iv, rho_f):
        # Evaluate M_tot once via n=1, then solve analytically and round up to a multiple of 8
        eb1 = panel_bound_Qlo_iv(a_iv, b_iv, rho_iv, 1, L_iv, A_iv, om_inf_iv, delta_iv, chi0_max_iv, m1, nu_max)
        if eb1 <= target_mp:
            n = 8
        else:
            ratio = float(eb1 / target_mp)
            n_est = 1 + math.ceil(math.log(ratio) / (2.0 * math.log(rho_f)))
            n = ((max(8, n_est) + 7) // 8) * 8
        while True:
            eb = panel_bound_Qlo_iv(a_iv, b_iv, rho_iv, n, L_iv, A_iv, om_inf_iv, delta_iv, chi0_max_iv, m1, nu_max)
            if eb <= target_mp:
                return n, eb
            n += 8

    # Near-origin panels [0, 4]: Bernstein ellipse stays inside |Im z| <= 0.4 < 0.5 (pole of digamma at z = i/2)
    while a < min(4.0, T_f) - 1e-12:
        b = min(a + 0.5, 4.0, T_f)
        h = (b - a) / 2.0
        Be = 0.4
        rho = (Be + math.sqrt(Be * Be + h * h)) / h
        a_iv, b_iv, rho_iv = mp.iv.mpf(str(a)), mp.iv.mpf(str(b)), mp.iv.mpf(str(rho))
        n, eb = _find_n_gl(a_iv, b_iv, rho_iv, rho)
        pans.append((a, b, n, rho, eb))
        a = b

    # Outer panels [4, T_inf]: rho = 2.0, half-width h <= hmax (keeps c - x_rad = a - 0.25*h >= 3 > 0 for all a >= 4, h <= 4)
    h_use = min(hmax, 3.0)
    while a < T_f - 1e-12:
        h = h_use
        if a + 2.0 * h >= T_f - 1e-9:
            h = (T_f - a) / 2.0
        b = min(a + 2.0 * h, T_f)
        a_iv, b_iv = mp.iv.mpf(str(a)), mp.iv.mpf(str(b))
        n, eb = _find_n_gl(a_iv, b_iv, rho_B_iv, rho_B)
        pans.append((a, b, n, rho_B, eb))
        a = b
    return pans


def tail_bounds_Qlo_iv(L_iv, Tinf_iv, A_iv, om_inf_iv, N: int, parity: str, pole_iv):
    """Rigorous mp.iv upper bounds on eps_D and eps_B for symbol (Omega(t) - om_inf) - W_lo(t) P_L(t) on [0, T_inf]."""
    x_iv = Tinf_iv * L_iv
    # On real t in [0, T_inf]: 0 <= W_lo(t) <= 1 (exact Poisson summation!), so |W_lo(t) P_L(t)| <= A_L!
    MPsi_iv = (
        mp.iv.log(mp.iv.mpf(5) / 4 + Tinf_iv / 2)
        + mp.iv.pi / 2
        + mp.iv.mpf(7) / 12
        + 4
        + mp.iv.log(mp.iv.pi)
        + abs(om_inf_iv)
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
        lr = n * mp.iv.log(x_iv) - _robbins_log_df_lb(n)
        j_ub = mp.iv.mpf(1) if iv_hi_mpf(lr) >= 0 else mp.iv.exp(lr)
        return iv_hi_mpf(2 * mp.iv.sqrt(L_iv * (mp.iv.mpf(n) + mp.iv.mpf(1) / 2)) * j_ub)

    def Pn_ub(n: int):
        lr = n * mp.iv.log(L_iv / 2) - _robbins_log_df_lb(n)
        ex_h = mp.iv.exp(L_iv / 2)
        cosh_h = (ex_h + mp.iv.mpf(1) / ex_h) / 2
        return iv_hi_mpf(2 * mp.iv.sqrt(L_iv * (mp.iv.mpf(n) + mp.iv.mpf(1) / 2)) * mp.iv.exp(lr) * cosh_h)

    Sb, SP = mp.iv.mpf(0), mp.iv.mpf(0)
    n = first
    thr = mp.mpf(10) ** (-(mp.iv.dps + 25))
    while True:
        tb, tp = bn_ub(n), Pn_ub(n)
        Sb += mp.iv.mpf(tb)
        SP += mp.iv.mpf(tp)
        if n > float(iv_hi_mpf(x_iv)) + 2:
            rb = iv_hi_mpf(mp.iv.sqrt(mp.iv.mpf(n + 2.5) / mp.iv.mpf(n + 0.5)) * x_iv * x_iv / mp.iv.mpf((2 * n + 3) * (2 * n + 5)))
            rp = iv_hi_mpf(mp.iv.sqrt(mp.iv.mpf(n + 2.5) / mp.iv.mpf(n + 0.5)) * (L_iv / 2) ** 2 / mp.iv.mpf((2 * n + 3) * (2 * n + 5)))
            if rb < 0.5 and rp < 0.5 and tb < thr and tp < thr:
                Sb += mp.iv.mpf(tb) * mp.iv.mpf(rb) / (1 - mp.iv.mpf(rb))
                SP += mp.iv.mpf(tp) * mp.iv.mpf(rp) / (1 - mp.iv.mpf(rp))
                break
        n += 2

    pref = Tinf_iv / mp.iv.pi * MPsi_iv
    epsD = iv_hi_mpf(pref * mp.iv.mpf(bn_ub(first)) * Sb + 2 * mp.iv.mpf(Pn_ub(first)) * SP)

    lead = [2 * k + (0 if parity == "even" else 1) for k in range(N)]
    s_lead = mp.iv.mpf(0)
    v_lead_max = mp.iv.mpf(0)
    for m in lead:
        vm = 2 * mp.iv.sqrt(L_iv * (mp.iv.mpf(m) + mp.iv.mpf(1) / 2))
        s_lead += vm
        if iv_hi_mpf(vm) > iv_hi_mpf(v_lead_max):
            v_lead_max = vm
    sp_lead = mp.iv.mpf(0)
    p_lead_max = mp.iv.mpf(0)
    for pv in pole_iv:
        ap = abs(pv)
        sp_lead += ap
        if iv_hi_mpf(ap) > iv_hi_mpf(p_lead_max):
            p_lead_max = ap

    # Coupling norm ||B||_2 <= sqrt(||B||_1 ||B||_inf)
    r1 = pref * v_lead_max * Sb + 2 * p_lead_max * SP
    c1 = pref * s_lead * mp.iv.mpf(bn_ub(first)) + 2 * sp_lead * mp.iv.mpf(Pn_ub(first))
    epsB = iv_hi_mpf(mp.iv.sqrt(r1 * c1))
    return epsD, epsB


def _shared_worker(args):
    chunk, L_mpi, om_inf_mpi, c0_mpi, delta_mpi, beta_mpi, ht_mpi, m1, comb_mpis, nu_max, dps, B = args
    mp.mp.dps = dps + 20
    mp.iv.dps = dps
    L_iv = iv_from_mpi(L_mpi)
    om_inf_iv = iv_from_mpi(om_inf_mpi)
    c0_iv = iv_from_mpi(c0_mpi)
    delta_iv = iv_from_mpi(delta_mpi)
    beta_iv = iv_from_mpi(beta_mpi)
    ht_iv = iv_from_mpi(ht_mpi)
    comb_iv = [(iv_from_mpi(wm), iv_from_mpi(lm)) for wm, lm in comb_mpis]
    log_pi = mp.iv.log(mp.iv.pi)
    scale_B = mp.iv.mpf(1 << B)
    G = B + 44

    out = []
    for k_idx, t_mpi, w_mpi in chunk:
        t_iv = iv_from_mpi(t_mpi)
        w_iv = iv_from_mpi(w_mpi)
        om_iv = iv_re_digamma_quarter(t_iv) - log_pi
        P_iv = mp.iv.mpf(0)
        for wp, lg in comb_iv:
            P_iv += 2 * wp * mp.iv.cos(t_iv * lg)
        Wlo_iv = mp.iv.mpf(0)
        for m in range(-(m1 - 1), m1):
            v = iv_kaiser_hat(t_iv - mp.iv.mpf(m) * ht_iv, c0_iv, delta_iv, beta_iv)
            Wlo_iv += v * v
        # Note: factor 1/pi because integral is on [0, T_inf] of even integrand!
        wtot_iv = w_iv * ((om_iv - om_inf_iv) - Wlo_iv * P_iv) / mp.iv.pi
        ws = wtot_iv * scale_B
        lo_i, hi_i = int(mp.floor(iv_lo_mpf(ws))), int(mp.ceil(iv_hi_mpf(ws)))
        mid_i = (lo_i + hi_i) >> 1
        rad_i = max(mid_i - lo_i, hi_i - mid_i)
        J_ints, R_j = sph_bessel_certified_ball(L_iv * t_iv, nu_max, B, G)
        out.append((k_idx, mid_i, rad_i, J_ints, R_j))
    return out


def certify_Qlo_arch_cap(
    X: int,
    delta_num: int,
    delta_den: int,
    beta_int: int,
    m1: int,
    T_inf_val: float,
    N: int,
    dps: int,
    B: int,
    workers: int,
    hmax: float,
    out_path: str,
):
    t0 = time.time()
    mp.mp.dps = dps + 25
    mp.iv.dps = dps

    L_iv = mp.iv.log(mp.iv.mpf(X)) / 2
    twoL_iv = mp.iv.log(mp.iv.mpf(X))
    comb_iv = prime_comb_iv(X)
    A_iv = mp.iv.mpf(0)
    for _, wp, _ in comb_iv:
        A_iv += 2 * wp

    ks = certify_kaiser_c0_and_tail(delta_num, delta_den, beta_int, m1, T_inf_val, dps=dps)
    delta_iv, beta_iv, ht_iv, Tinf_iv = ks["delta_iv"], ks["beta_iv"], ks["ht_iv"], ks["Tinf_iv"]
    c0_iv, chi0_max_iv, S_lat_tail_iv = ks["c0_iv"], ks["chi0_max_iv"], ks["S_lat_tail_iv"]
    T0_iv = mp.iv.mpf(m1) * ht_iv
    om_inf_iv = iv_re_digamma_quarter(Tinf_iv) - mp.iv.log(mp.iv.pi)
    E_tail_ub = iv_hi_mpf(A_iv * S_lat_tail_iv)

    nu_max = 2 * N + 1
    print(
        f"[1] X={X} (2L={fnum(twoL_iv, 7)}), delta={delta_num}/{delta_den}, beta={beta_int}, "
        f"m1={m1} (T0={fnum(T0_iv, 6)}), T_inf={T_inf_val}, om_inf={fnum(om_inf_iv, 6)}, "
        f"S_lat_tail={fnum(S_lat_tail_iv.b, 4)}, E_tail={fnum(E_tail_ub, 4)} ({time.time()-t0:.1f} s)",
        flush=True,
    )

    t1 = time.time()
    pans = build_panels_Qlo(Tinf_iv, L_iv, A_iv, om_inf_iv, delta_iv, chi0_max_iv, m1, nu_max, target_err="1e-30", hmax=hmax)
    eQ_ub = iv_hi_mpf(sum((mp.iv.mpf(p[4]) for p in pans), mp.iv.mpf(0)))
    gl_cache = {}
    t_nodes, w_nodes = [], []
    for a, b, n_gl, _, _ in pans:
        if n_gl not in gl_cache:
            gl_cache[n_gl] = gauss_legendre_certified(n_gl, dps=dps)
        gx, gw = gl_cache[n_gl]
        a_iv, b_iv = mp.iv.mpf(str(a)), mp.iv.mpf(str(b))
        mid, half = (a_iv + b_iv) / 2, (b_iv - a_iv) / 2
        for xk, wk in zip(gx, gw):
            t_nodes.append(mid + half * xk)
            w_nodes.append(half * wk)
    K = len(t_nodes)
    print(f"[2] Panels & GL nodes certified ({time.time()-t1:.1f} s): {len(pans)} panels, K={K} (max_n_gl={max(p[2] for p in pans)}), eQ={fnum(eQ_ub, 4)}", flush=True)

    t2 = time.time()
    items = [(q, iv_to_mpi(t_nodes[q]), iv_to_mpi(w_nodes[q])) for q in range(K)]
    chunks = [items[i::workers] for i in range(workers)]
    comb_mpis = [(iv_to_mpi(wp), iv_to_mpi(lg)) for _, wp, lg in comb_iv]
    worker_args = [
        (ch, iv_to_mpi(L_iv), iv_to_mpi(om_inf_iv), iv_to_mpi(c0_iv), iv_to_mpi(delta_iv), iv_to_mpi(beta_iv), iv_to_mpi(ht_iv), m1, comb_mpis, nu_max, dps, B)
        for ch in chunks
    ]
    W_int = [0] * K
    W_rad = [0] * K
    J_table = [None] * K
    R_j_all = [0] * K
    with ProcessPoolExecutor(max_workers=workers) as ex:
        for part in ex.map(_shared_worker, worker_args):
            for q, mid_i, rad_i, j_row, rj in part:
                W_int[q] = mid_i
                W_rad[q] = rad_i
                J_table[q] = j_row
                R_j_all[q] = rj
    print(f"[3] Shared weights + Bessel table certified ({time.time()-t2:.1f} s): max_w_ulp={max(W_rad)}, max_j_ulp={max(R_j_all)} (2^-{B})", flush=True)

    scale_B = mp.iv.mpf(1 << B)
    grain_iv = mp.iv.mpf(1) / scale_B
    CSH = B + 32
    scale_CSH = mp.ldexp(1, CSH)
    mask_CSH = (1 << CSH) - 1
    half_B = 1 << (B - 1)
    half_Bp1 = 1 << B
    om_s = om_inf_iv * scale_B
    om_lo_i, om_hi_i = int(mp.floor(iv_lo_mpf(om_s))), int(mp.ceil(iv_hi_mpf(om_s)))
    om_int = (om_lo_i + om_hi_i) >> 1
    delta_om = iv_hi_mpf(mp.iv.mpf(max(om_int - om_lo_i, om_hi_i - om_int)) / scale_B)
    M_limbs = max(8, (B + 32 + 23) // 24)

    results = {}
    for par in ("even", "odd"):
        ts = time.time()
        modes = [2 * k + (0 if par == "even" else 1) for k in range(N)]
        sgn = (lambda n: (-1) ** (n // 2)) if par == "even" else (lambda n: (-1) ** ((n - 1) // 2))
        pole_iv = pole_vector_certified(L_iv, modes)
        epsD, epsB = tail_bounds_Qlo_iv(L_iv, Tinf_iv, A_iv, om_inf_iv, N, par, pole_iv)

        coef_mid, coef_rad = [], []
        Vmax_iv = mp.iv.mpf(0)
        for n in modes:
            cn_iv = mp.iv.mpf(sgn(n)) * 2 * mp.iv.sqrt(L_iv * (mp.iv.mpf(n) + mp.iv.mpf(1) / 2))
            if iv_hi_mpf(abs(cn_iv)) > iv_hi_mpf(Vmax_iv):
                Vmax_iv = abs(cn_iv)
            cs = cn_iv * scale_CSH
            lo_i, hi_i = int(mp.floor(iv_lo_mpf(cs))), int(mp.ceil(iv_hi_mpf(cs)))
            mid_i = (lo_i + hi_i) >> 1
            coef_mid.append(mid_i)
            coef_rad.append(max(mid_i - lo_i, hi_i - mid_i))

        V_obj = np.empty((K, N), dtype=object)
        U_obj = np.empty((K, N), dtype=object)
        delta_V_row = [mp.mpf(0)] * K
        for q in range(K):
            Jrow = J_table[q]
            Rj = R_j_all[q]
            wq = W_int[q]
            row_max_err = 0
            for m_i, (n, cmid, crad) in enumerate(zip(modes, coef_mid, coef_rad)):
                jn = Jrow[n]
                v_ij = (jn * cmid) >> CSH
                V_obj[q, m_i] = v_ij
                U_obj[q, m_i] = (wq * v_ij + half_B) >> B
                err_num = Rj * (abs(cmid) + crad) + abs(jn) * crad
                err_ulp = ((err_num + mask_CSH) >> CSH) + 1
                if err_ulp > row_max_err:
                    row_max_err = err_ulp
            delta_V_row[q] = iv_hi_mpf(mp.iv.mpf(row_max_err) / scale_B)

        C_raw = exact_matmul_int(U_obj.T, V_obj)
        del U_obj, V_obj

        sgn_pole = 1 if par == "even" else -1
        P_int, delta_P = [], []
        max_p_ub = mp.iv.mpf(0)
        for pv in pole_iv:
            if iv_hi_mpf(abs(pv)) > iv_hi_mpf(max_p_ub):
                max_p_ub = abs(pv)
            ps = pv * scale_B
            lo_i, hi_i = int(mp.floor(iv_lo_mpf(ps))), int(mp.ceil(iv_hi_mpf(ps)))
            mid_i = (lo_i + hi_i) >> 1
            P_int.append(mid_i)
            delta_P.append(iv_hi_mpf(mp.iv.mpf(max(mid_i - lo_i, hi_i - mid_i)) / scale_B))

        A_obj = np.empty((N, N), dtype=object)
        for i in range(N):
            for j in range(i, N):
                cij = (int(C_raw[i, j]) + int(C_raw[j, i]) + half_Bp1) >> (B + 1)
                pij = (2 * P_int[i] * P_int[j] + half_B) >> B
                val = cij + sgn_pole * pij + (om_int if i == j else 0)
                A_obj[i, j] = val
                A_obj[j, i] = val
        del C_raw

        err_quad_sum = mp.iv.mpf(0)
        for q in range(K):
            dWq = mp.iv.mpf(W_rad[q]) * grain_iv
            dVq = mp.iv.mpf(delta_V_row[q])
            Wq_ub = mp.iv.mpf(abs(W_int[q])) * grain_iv
            Vt = Vmax_iv + dVq
            err_quad_sum += dWq * (Vmax_iv ** 2) + Wq_ub * dVq * (Vmax_iv + Vt) + (grain_iv / 2) * Vt
        dP_max = mp.iv.mpf(max(delta_P))
        err_pole = 2 * dP_max * (2 * max_p_ub + dP_max) + grain_iv / 2
        entry_err = iv_hi_mpf(mp.iv.mpf(eQ_ub) + err_quad_sum + grain_iv / 2 + err_pole + mp.iv.mpf(delta_om))
        c_err = iv_hi_mpf(mp.iv.mpf(N) * mp.iv.mpf(entry_err))

        # Check tail diagonal dominance (Gershgorin / Schur complement): om_inf - epsD - epsB > 1 >> any shift/kappa
        tail_diag_lb = iv_lo_mpf(om_inf_iv - mp.iv.mpf(epsD) - mp.iv.mpf(epsB))
        assert tail_diag_lb > 1, f"Tail diagonal not strongly positive: {tail_diag_lb}"

        # Try unshifted (strictly positive!) first; if it fails, find smallest shift_neg = 10^{-k} that succeeds!
        L0, fail0 = cholesky_fixed_fast(A_obj, B, 0, M_limbs=M_limbs)
        if L0 is not None:
            r0_int = exact_llT_residual_inf(A_obj, B, 0, L0)
            r0_ub = iv_hi_mpf(mp.iv.mpf(r0_int) / (scale_B * scale_B))
            # Check if even a small POSITIVE shift succeeds to certify strict positivity!
            best_pos_kappa = None
            for exp_k in range(10, 26):
                sh_pos = int(mp.ceil(iv_hi_mpf(mp.iv.mpf(10) ** (-exp_k) * scale_B)))
                Ls, _ = cholesky_fixed_fast(A_obj, B, sh_pos, M_limbs=M_limbs)
                if Ls is not None:
                    rs_int = exact_llT_residual_inf(A_obj, B, sh_pos, Ls)
                    rs_ub = iv_hi_mpf(mp.iv.mpf(rs_int) / (scale_B * scale_B))
                    sh_lb = iv_lo_mpf(mp.iv.mpf(sh_pos) / scale_B)
                    kap = iv_lo_mpf(mp.iv.mpf(sh_lb) - mp.iv.mpf(c_err) - mp.iv.mpf(rs_ub) - mp.iv.mpf(epsB) - mp.iv.mpf(E_tail_ub))
                    if kap > 0:
                        best_pos_kappa = (kap, rs_ub, exp_k)
                        break
            if best_pos_kappa is not None:
                kap, rs_ub, exp_k = best_pos_kappa
                eta_lo_ub = mp.mpf(0)
                status = "CERTIFIED_STRICTLY_POSITIVE"
                cert_bound_str = f"+{fnum(kap, 6)} (strictly positive!)"
                r_used = rs_ub
                shift_used = f"+1e-{exp_k}"
            else:
                eta_lo_ub = iv_hi_mpf(mp.iv.mpf(c_err) + mp.iv.mpf(r0_ub) + mp.iv.mpf(epsB) + mp.iv.mpf(E_tail_ub))
                status = "CERTIFIED_LOWER_BOUND"
                cert_bound_str = f"-{fnum(eta_lo_ub, 6)}"
                r_used = r0_ub
                shift_used = "0"
        else:
            # Binary search over shift ladder from 1e-28 up to 5e-5 (at most ~7 Cholesky calls!)
            ladder = [(exp_k, mult) for exp_k in range(28, 4, -1) for mult in (1, 2, 5)]
            lo_idx, hi_idx = 0, len(ladder) - 1
            best_L, best_item = None, None
            while lo_idx <= hi_idx:
                mid_idx = (lo_idx + hi_idx) // 2
                exp_k, mult = ladder[mid_idx]
                sh_val = mp.mpf(mult) * (mp.mpf(10) ** (-exp_k))
                sh_int = int(mp.ceil(iv_hi_mpf(mp.iv.mpf(sh_val) * scale_B)))
                Ls, _ = cholesky_fixed_fast(A_obj, B, -sh_int, M_limbs=M_limbs)
                if Ls is not None:
                    best_L = Ls
                    best_item = (exp_k, mult, sh_int)
                    hi_idx = mid_idx - 1
                else:
                    lo_idx = mid_idx + 1
            assert best_L is not None, f"Failed to certify lower bound for X={X} {par}"
            exp_k, mult, sh_int = best_item
            rs_int = exact_llT_residual_inf(A_obj, B, -sh_int, best_L)
            rs_ub = iv_hi_mpf(mp.iv.mpf(rs_int) / (scale_B * scale_B))
            sh_ub = iv_hi_mpf(mp.iv.mpf(sh_int) / scale_B)
            eta_lo_ub = iv_hi_mpf(mp.iv.mpf(sh_ub) + mp.iv.mpf(c_err) + mp.iv.mpf(rs_ub) + mp.iv.mpf(epsB) + mp.iv.mpf(E_tail_ub))
            r_used = rs_ub
            shift_used = f"-{mult}e-{exp_k}"
            status = "CERTIFIED_LOWER_BOUND"
            cert_bound_str = f"-{fnum(eta_lo_ub, 6)}"

        rec = {
            "X": X,
            "2L": fnum(twoL_iv, 10),
            "parity": par,
            "delta": f"{delta_num}/{delta_den}",
            "beta_kaiser": beta_int,
            "m1": m1,
            "T0": fnum(T0_iv, 8),
            "T_inf": T_inf_val,
            "Omega_T_inf": fnum(om_inf_iv, 8),
            "N_modes": N,
            "K_nodes": K,
            "dps": dps,
            "bits": B,
            "S_lat_tail_ub": fnum(S_lat_tail_iv.b, 5),
            "E_tail_stopband_ub": fnum(E_tail_ub, 5),
            "eQ_ATAP_19_3": fnum(eQ_ub, 5),
            "c_err_operator_norm_ub": fnum(c_err, 5),
            "eps_D_iv": fnum(epsD, 5),
            "eps_B_iv": fnum(epsB, 5),
            "exact_residual_r": fnum(r_used, 5),
            "cholesky_shift_used": shift_used,
            "CERTIFIED_eta_lo_ub": fnum(eta_lo_ub, 6),
            "CERTIFIED_lower_bound": cert_bound_str,
            "status": status,
            "sector_seconds": round(time.time() - ts, 1),
        }
        results[par] = rec
        print(
            f"  [{par}] {status}: Q_lo^{{arch,cap}}(f) >= {cert_bound_str} ||f||_2^2 | "
            f"shift={shift_used}, E_tail={fnum(E_tail_ub, 3)}, c_err={fnum(c_err, 3)}, r={fnum(r_used, 3)}, "
            f"eps_B={fnum(epsB, 3)} ({rec['sector_seconds']} s)",
            flush=True,
        )

    # Combine both parities for complex f in L^2(-L, L)
    eta_complex_ub = max(mp.mpf(results["even"]["CERTIFIED_eta_lo_ub"]), mp.mpf(results["odd"]["CERTIFIED_eta_lo_ub"]))
    payload = {
        "X": X,
        "2L": fnum(twoL_iv, 10),
        "CERTIFIED_complex_eta_lo_ub": fnum(eta_complex_ub, 6),
        "total_wall_seconds": round(time.time() - t0, 1),
        "even": results["even"],
        "odd": results["odd"],
    }
    Path(out_path).parent.mkdir(parents=True, exist_ok=True)
    Path(out_path).write_text(json.dumps(payload, indent=2), encoding="utf-8")
    print(f"[DONE] X={X}: complex Q_lo^{{arch,cap}}(f) >= -{fnum(eta_complex_ub, 6)} ||f||_2^2 in {payload['total_wall_seconds']} s -> {out_path}\n", flush=True)


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("--X", type=int, required=True)
    ap.add_argument("--beta", type=int, required=True)
    ap.add_argument("--m1", type=int, required=True)
    ap.add_argument("--T_inf", type=float, required=True)
    ap.add_argument("--N", type=int, required=True)
    ap.add_argument("--dps", type=int, default=60)
    ap.add_argument("--bits", type=int, default=170)
    ap.add_argument("--hmax", type=float, default=10.0)
    ap.add_argument("--workers", type=int, default=4)
    ap.add_argument("--out", type=str, required=True)
    a = ap.parse_args()
    certify_Qlo_arch_cap(a.X, 1, 2, a.beta, a.m1, a.T_inf, a.N, a.dps, a.bits, a.workers, a.hmax, a.out)
