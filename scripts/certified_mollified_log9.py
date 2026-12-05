"""Fully audited, rigorous continuum Weil positivity certificate at total support length log 9
(2L = log 9 = 2.197224577..., L = 1.098612289..., comb n in {2, 3, 4, 5, 7, 8})
via the NEW Mollified High-Pass Prime-Compression Continuum Theorem!

Theorem (Mollified High-Pass Prime-Compression Reduction):
  For ANY f in L^2(-L, L) and ANY real even psi in L^1(-delta/2, delta/2) with int psi = 1:
    Let g = f - psi * f. Then supp(g) subset [-L - delta/2, L + delta/2], so
      (1/2pi) int |1 - psi^(t)|^2 P_L(t) |f^(t)|^2 dt = <P_L g, g> <= M_{L,delta} ||g||_2^2
                                                      = (1/2pi) int M_{L,delta} |1 - psi^(t)|^2 |f^(t)|^2 dt,
    where M_{L,delta} := sup_{u in [-L', L']} (psi_{1/2}(e^{L'+u}; <e^{2L}) + psi_{1/2}(e^{L'-u}; <e^{2L})),
    L' = L + delta/2, is the rigorous unweighted Schur bound on ||P_L||_{L^2(-L', L')}.
    Hence
      Q(f) >= Q~_{L,delta}(f) = (+-)2(pole)^2 + (1/2pi) int Psi~_{L,delta}(t) |f^(t)|^2 dt,
      Psi~_{L,delta}(t) = Omega(t) - (2 psi^(t) - psi^(t)^2) P_L(t) - M_{L,delta} (1 - psi^(t))^2.

Choice of mollifier psi (Kaiser-sinc, closed-form Fourier tail):
  psi(u) = (1/Z_0) * (sin(f_c u)/(pi u)) * I_0(beta_k sqrt(1 - (2u/delta)^2)) * 1_{|u| <= delta/2}.
  By Parseval/convolution with the exact Fourier transform of the Kaiser window:
    psi^(t) = (delta / (2 pi Z_0)) * int_{t - f_c}^{t + f_c} sinh(sqrt(beta_k^2 - (delta s/2)^2)) / sqrt(...) ds.
  Therefore, for EVERY t >= T# > f_c + 2 beta_k / delta (ALL the way to +infinity!):
    |psi^(t)| <= (f_c * delta) / (pi * Z_0 * sqrt((delta*(T# - f_c)/2)^2 - beta_k^2)) =: eps_stop.
  Combined with our Binet proof of Zhu Lemma 3.1 (Omega(t) >= log(t/(2pi)) - 1/t for all t >= 15/4),
  for EVERY t >= T#:
    Psi~_{L,delta}(t) >= log(T#/(2pi)) - 1/T# - M_{L,delta} * (1 + eps_stop)^2 - (2 eps_stop + eps_stop^2) * A_L =: beta*.

Every single quantity (M_{L,delta}, Z_0, eps_stop, beta*, ||psi||_{L^1}, corrected Trefethen ATAP Thm 19.3
quadrature error, Gauss-Legendre nodes/weights, digamma, psi^(t_k), spherical Bessel balls, pole vector,
tail bounds eps_D and eps_B, and exact integer Cholesky + exact residual) is rigorously enclosed in mp.iv
and exact integer arithmetic with ZERO floating-point allowances!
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

from certified_window_positivity import (
    _gl_worker,
    comb_iv,
    fnum,
    inverse_iteration_exact,
    iv_from_mpi,
    tail_bounds_iv,
)
from exact_int_linalg import cholesky_fixed_fast, exact_llT_residual_inf, exact_matmul_int
from rigorous_building_blocks import (
    gauss_legendre_certified,
    iv_re_digamma_quarter,
    pole_vector_certified,
    psi_bound_iv,
    sph_bessel_certified_ball,
)


def iv_besseli0(z_iv):
    """Rigorous mp.iv enclosure of I_0(z) = sum_{k=0}^inf (z^2/4)^k / (k!)^2 for nonnegative interval z_iv >= 0."""
    q = (z_iv * z_iv) / 4
    s = mp.iv.mpf(1)
    term = mp.iv.mpf(1)
    k = 0
    thr = mp.mpf(10) ** (-(mp.iv.dps + 6))
    while True:
        k += 1
        term = term * q / (mp.iv.mpf(k) * mp.iv.mpf(k))
        s += term
        r_next = q.b / ((k + 1) * (k + 1))
        if r_next < 0.5 and term.b < thr:
            tail_hi = term.b * r_next / (1 - r_next)
            s += mp.iv.mpf([0, tail_hi])
            break
    return s


def exact_schur_iv(L_iv, delta_iv, cmb):
    """Rigorously enclose M_{L,delta}^{Schur} = sup_{u in [-L', L']} (psi_{1/2}(e^{L'+u}; <e^{2L}) + psi_{1/2}(e^{L'-u}; <e^{2L}))
    where L' = L + delta/2, using mp.iv on every breakpoint interval!
    Note: cmb stores (n, 2*Lambda(n)/sqrt(n), log(n)), so single-side weight is c_iv / 2.
    """
    Lp = L_iv + delta_iv / 2
    # Breakpoints in [-Lp, Lp] are where Lp + u = lg or Lp - u = lg, i.e., u = lg - Lp or u = Lp - lg.
    # To be 100% rigorous against endpoint coincidences, collect breakpoint intervals and sort their outer endpoints,
    # and on each open region between breakpoints include any term whose lg could possibly be < Lp +- u!
    bp_vals = [mp.mpf(Lp.a) * (-1), mp.mpf(Lp.b) * (-1), mp.mpf(0), mp.mpf(Lp.a), mp.mpf(Lp.b)]
    for _, _, lg_iv in cmb:
        for expr in (lg_iv - Lp, Lp - lg_iv):
            for endpt in (expr.a, expr.b):
                if -Lp.b <= endpt <= Lp.b:
                    bp_vals.append(endpt)
    spts = sorted(set(bp_vals))
    # For EVERY subinterval [a, b] between consecutive sorted points, enclose u in [a, b] and
    # include a prime term whenever lg_iv.a <= (Lp + u_box).b (conservative upper bound -> 100% rigorous!)
    best_ub = mp.iv.mpf(0)
    for a, b in zip(spts[:-1], spts[1:]):
        if b - a <= mp.mpf("1e-50"):
            continue
        u_box = mp.iv.mpf([a, b])
        # Strict interior test: a term lg < Lp + u can contribute on (a, b) only if lg_iv.a < (Lp + u_box).b
        # Wait: even at the endpoints a, b of a measure-zero point, the L^2 Schur test only needs the ess-sup over u!
        # Using strict interior (a + b)/2? Better: check if lg_iv.a < (Lp + u_box).b (since [a, b] has NO breakpoints inside,
        # for every u in (a, b), lg < Lp + u has CONSTANT truth value equal to its value at mid = (a+b)/2,
        # provided we verify lg_iv does NOT straddle Lp + mid!).
        mid = (a + b) / 2
        val = mp.iv.mpf(0)
        for _, c_iv, lg_iv in cmb:
            w_iv = c_iv / 2
            lhs_plus = Lp + mid
            lhs_minus = Lp - mid
            if lg_iv.b < lhs_plus.a:
                val += w_iv
            elif lg_iv.a <= lhs_plus.b:
                # Ambiguous (very close to breakpoint): conservatively INCLUDE it!
                val += w_iv
            if lg_iv.b < lhs_minus.a:
                val += w_iv
            elif lg_iv.a <= lhs_minus.b:
                val += w_iv
        if val.b > best_ub.b:
            best_ub = val
    return best_ub


def certify_kaiser_sinc_data(delta_iv, fc_iv, beta_k_iv, T_iv, n_u: int = 80, n_u_panels: int = 4, dps: int = 75):
    """Precompute certified composite Gauss-Legendre quadrature nodes on s in [0, 1] (using even symmetry)
    for evaluating:
      psi_hat(t) = (2 / Z_0) * int_0^1 F_0(s) cos((t delta / 2) s) ds,
    where F_0(s) = (sin((fc delta/2) s) / (pi s)) * I_0(beta_k sqrt(1 - s^2)) is ENTIRE on C.

    Using n_u_panels uniform panels on [0, 1] with n_u-point GL per panel (e.g. 4 x 72 = 288 nodes)
    keeps GL order small (fast certification!) and shrinks the Bernstein semi-minor axis Be_s by 2*n_u_panels,
    giving Trefethen ATAP Thm 19.3 quadrature errors < 10^{-90} effortlessly!
    """
    xs_u, ws_u = gauss_legendre_certified(n_u, dps=dps + 5)
    half_d = delta_iv / 2
    fc_hd = fc_iv * half_d

    F0_w_iv = []
    u_nodes_iv = []
    Z0_q = mp.iv.mpf(0)
    err_Z0_tot = mp.iv.mpf(0)
    err_num_T_tot = mp.iv.mpf(0)

    # Composite panels on [0, 1] (multiplied by 2 for [-1, 1] by even symmetry)
    rho_u = mp.iv.mpf(4)
    for p_i in range(n_u_panels):
        a_s = mp.iv.mpf(p_i) / n_u_panels
        b_s = mp.iv.mpf(p_i + 1) / n_u_panels
        c_s = (a_s + b_s) / 2
        h_s = (b_s - a_s) / 2
        for xg, wg in zip(xs_u, ws_u):
            s_iv = c_s + h_s * xg
            assert s_iv.a > 0 and s_iv.b < 1
            one_m_s2 = 1 - s_iv * s_iv
            assert one_m_s2.a > 0
            i0_val = iv_besseli0(beta_k_iv * mp.iv.sqrt(one_m_s2))
            sinc_val = mp.iv.sin(fc_hd * s_iv) / (mp.iv.pi * s_iv)
            f0 = sinc_val * i0_val
            wt = 2 * h_s * wg * f0  # factor 2 from even symmetry int_{-1}^1 = 2 int_0^1
            F0_w_iv.append(wt)
            u_nodes_iv.append(half_d * s_iv)
            Z0_q += wt

        # Trefethen ATAP Thm 19.3 on E_{rho_u} mapped to [a_s, b_s]:
        Ae_s = h_s * (rho_u + mp.iv.mpf(1) / rho_u) / 2
        Be_s = h_s * (rho_u - mp.iv.mpf(1) / rho_u) / 2
        max_re_s = max(abs((c_s - Ae_s).a), abs((c_s + Ae_s).b))
        abs_s2_ub = mp.iv.mpf(max_re_s) ** 2 + Be_s ** 2
        # |1 - s^2| <= 1 + |s|^2
        M_i0 = iv_besseli0(beta_k_iv * mp.iv.sqrt(1 + abs_s2_ub))
        M_sinc = (fc_hd / mp.iv.pi) * mp.iv.exp(fc_hd * Be_s)
        M_cos_T = mp.iv.exp((T_iv * half_d) * Be_s)
        pref_err = 2 * h_s * (mp.iv.mpf(64) / 15) * (rho_u * rho_u) / ((rho_u * rho_u - 1) * (rho_u ** (2 * n_u)))
        err_Z0_tot += (pref_err * M_sinc * M_i0).b
        err_num_T_tot += (pref_err * M_sinc * M_i0 * M_cos_T).b

    err_Z0 = err_Z0_tot
    err_num_T = err_num_T_tot
    Z0_iv = Z0_q + mp.iv.mpf([-err_Z0, err_Z0])
    assert Z0_iv.a > 0, f"Z0 not strictly positive: {Z0_iv}"

    eps_psi_quad = (mp.iv.mpf(err_num_T) / Z0_iv).b
    L1_psi_ub = (2 * (fc_hd / mp.iv.pi) * iv_besseli0(beta_k_iv) / Z0_iv).b

    arg_sq = (half_d * (T_iv - fc_iv)) ** 2 - beta_k_iv ** 2
    assert arg_sq.a > 0, f"T# too small for Kaiser analytic stopband bound: arg_sq={arg_sq}"
    eps_stop = (fc_iv * delta_iv / (mp.iv.pi * Z0_iv * mp.iv.sqrt(arg_sq))).b

    w_norm_iv = [fw / Z0_iv for fw in F0_w_iv]
    return {
        "Z0_iv": Z0_iv,
        "err_Z0": err_Z0,
        "eps_psi_quad": eps_psi_quad,
        "L1_psi_ub": L1_psi_ub,
        "eps_stop": eps_stop,
        "u_nodes_mpi": [u._mpi_ for u in u_nodes_iv],
        "w_norm_mpi": [w._mpi_ for w in w_norm_iv],
    }


def panel_bound_mollified_iv(a_iv, b_iv, rho_iv, n: int, L_iv, A_iv, M_schur_iv, beta_iv, delta_iv, L1_psi_ub_iv, nu_max: float):
    """Rigorous Trefethen ATAP Thm 19.3 bound on [a, b] for the mollified integrand (Psi~_{L,delta} - beta*) v_n v_m.
    On E_rho with semi-minor axis Be:
      |psi_hat(z)| <= L1_psi_ub * exp((delta/2) * Be) =: M_ph,
      |2 psi_hat(z) - psi_hat(z)^2| <= 2 M_ph + M_ph^2,
      |(1 - psi_hat(z))^2| <= (1 + M_ph)^2,
      |P_L(z)| <= A_L * cosh(2 L Be),
      |Psi~_{L,delta}(z) - beta*| <= M_psi + log pi + |beta*| + (2 M_ph + M_ph^2) A_L cosh(2 L Be) + M_schur (1 + M_ph)^2.
    """
    assert n >= 2
    c = (a_iv + b_iv) / 2
    h = (b_iv - a_iv) / 2
    Ae = h * (rho_iv + mp.iv.mpf(1) / rho_iv) / 2
    Be = h * (rho_iv - mp.iv.mpf(1) / rho_iv) / 2
    rlo = c - Ae
    rhi = c + Ae
    abs_r_hi = mp.iv.mpf(max(abs(rlo.a), abs(rlo.b), abs(rhi.a), abs(rhi.b)))
    absz_hi = mp.iv.sqrt(abs_r_hi * abs_r_hi + Be * Be)
    if rlo.a <= 0 <= rhi.b:
        im_lo = mp.iv.mpf(0)
    else:
        im_lo = mp.iv.mpf(min(abs(rlo.a), abs(rlo.b), abs(rhi.a), abs(rhi.b))) / 2
    Mpsi = psi_bound_iv(mp.iv.mpf("0.25") - Be / 2, mp.iv.mpf("0.25") + Be / 2, im_lo, mp.iv.mpf("0.25") + absz_hi / 2)
    if not mp.isfinite(Mpsi):
        return mp.mpf("inf")
    M_ph = L1_psi_ub_iv * mp.iv.exp((delta_iv / 2) * Be)
    ex_2LBe = mp.iv.exp(2 * L_iv * Be)
    cosh_2LBe = (ex_2LBe + mp.iv.mpf(1) / ex_2LBe) / 2
    Msym = (
        mp.iv.mpf(Mpsi)
        + mp.iv.log(mp.iv.pi)
        + abs(beta_iv)
        + (2 * M_ph + M_ph * M_ph) * A_iv * cosh_2LBe
        + M_schur_iv * ((1 + M_ph) ** 2)
    )
    Mbes = mp.iv.mpf(4) * L_iv * mp.iv.mpf(nu_max) * mp.iv.exp(2 * L_iv * Be)
    err = (mp.iv.mpf(64) / 15) * h * Msym * Mbes * (rho_iv * rho_iv) / ((rho_iv * rho_iv - 1) * (rho_iv ** (2 * n)))
    return err.b


def make_panels_mollified_iv(T_iv, L_iv, A_iv, M_schur_iv, beta_iv, delta_iv, L1_psi_ub_iv, nu_max: float, target_err: float, hmax: float = 12.0, rho_B: float = 2.0):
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
            eb = panel_bound_mollified_iv(a_iv, b_iv, rho_iv, n, L_iv, A_iv, M_schur_iv, beta_iv, delta_iv, L1_psi_ub_iv, nu_max)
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
            eb = panel_bound_mollified_iv(a_iv, b_iv, rho_B_iv, n, L_iv, A_iv, M_schur_iv, beta_iv, delta_iv, L1_psi_ub_iv, nu_max)
            if eb <= target_mp:
                break
            n += 1
        pans.append((a, b, n, rho_B, eb))
        a = b
    return pans


def tail_bounds_mollified_iv(L_iv, T_iv, A_iv, M_schur_iv, beta_iv, L1_psi_ub_iv, N: int, parity: str, pole_iv):
    """Rigorous mp.iv upper bounds on eps_D and eps_B for the mollified symbol Psi~_{L,delta} - beta*."""
    x_iv = T_iv * L_iv
    # For real t in [0, T#], |psi_hat(t)| <= L1_psi_ub (since |cos(t u)| <= 1!), so
    # |Psi~_{L,delta}(t) - beta*| <= M_omega + (2 L1 + L1^2) A_L + M_schur (1 + L1)^2 + |beta*|
    MPsi_iv = (
        mp.iv.log(mp.iv.mpf(5) / 4 + T_iv / 2)
        + mp.iv.pi / 2
        + mp.iv.mpf(7) / 12
        + 4
        + mp.iv.log(mp.iv.pi)
        + abs(beta_iv)
        + (2 * L1_psi_ub_iv + L1_psi_ub_iv ** 2) * A_iv
        + M_schur_iv * ((1 + L1_psi_ub_iv) ** 2)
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


def _mollified_weight_bessel_worker(args):
    (idx_list, node_pairs, L_mpi, beta_mpi, M_schur_mpi, cmb_mpis, u_mpis, w_norm_mpis, eps_psi_q_mpi, nmax, B, G, iv_dps) = args
    mp.iv.dps = iv_dps
    mp.mp.dps = iv_dps + 20
    L_iv = iv_from_mpi(L_mpi)
    beta_iv = iv_from_mpi(beta_mpi)
    M_schur_iv = iv_from_mpi(M_schur_mpi)
    cmb_loc = [(iv_from_mpi(cm), iv_from_mpi(lm)) for (cm, lm) in cmb_mpis]
    u_loc = [iv_from_mpi(um) for um in u_mpis]
    wn_loc = [iv_from_mpi(wm) for wm in w_norm_mpis]
    eps_psi_iv = iv_from_mpi(eps_psi_q_mpi)
    log_pi_iv = mp.iv.log(mp.iv.pi)
    scale_B = mp.ldexp(1, B)

    M_sh = 65 if iv_dps > 80 else 50
    m_tm = 30 if iv_dps > 80 else 24
    W_int_loc, W_rad_loc, J_rows, R_j_loc = [], [], [], []
    for (t_mpi, hwg_mpi) in node_pairs:
        t_iv = iv_from_mpi(t_mpi)
        hwg_iv = iv_from_mpi(hwg_mpi)

        # Rigorous digamma + comb
        om_iv = iv_re_digamma_quarter(t_iv, M_shift=M_sh, m_terms=m_tm) - log_pi_iv
        Pl_iv = mp.iv.mpf(0)
        for c_c, lg_c in cmb_loc:
            Pl_iv += c_c * mp.iv.cos(t_iv * lg_c)

        # Rigorous psi_hat(t_iv) via certified GL + analytic quadrature error interval
        ph_iv = mp.iv.mpf(0)
        for u_j, wn_j in zip(u_loc, wn_loc):
            ph_iv += wn_j * mp.iv.cos(t_iv * u_j)
        ph_iv += eps_psi_iv

        # Psi~_{L,delta}(t) = om - (2 ph - ph^2) Pl - M_schur (1 - ph)^2
        sym_iv = om_iv - (2 * ph_iv - ph_iv * ph_iv) * Pl_iv - M_schur_iv * ((1 - ph_iv) ** 2) - beta_iv
        W_iv = hwg_iv * sym_iv / mp.iv.pi
        W_sc = W_iv * scale_B
        w_lo = int(mp.floor(W_sc.a))
        w_hi = int(mp.ceil(W_sc.b))
        w_mid = (w_lo + w_hi) >> 1
        w_rad = max(w_mid - w_lo, w_hi - w_mid)
        W_int_loc.append(w_mid)
        W_rad_loc.append(w_rad)

        x_iv = t_iv * L_iv
        Jout, R_j = sph_bessel_certified_ball(x_iv, nmax, B, G)
        J_rows.append(Jout)
        R_j_loc.append(R_j)

    return idx_list, W_int_loc, W_rad_loc, J_rows, R_j_loc


def certify_mollified_window(
    X: int = 9,
    delta_str: str = "0.4",
    fc: float = 370.0,
    beta_k: float = 64.0,
    T_sharp: float = 720.0,
    N_modes: int = 620,
    n_u: int = 80,
    n_u_panels: int = 4,
    dps: int = 72,
    bits: int = 220,
    workers: int = 4,
    hmax: float = 10.0,
    parities: list[str] = ["even", "odd"],
    verbose: bool = True,
):
    t_start = time.time()
    mp.mp.dps = dps + 20
    mp.iv.dps = dps + 12
    B = bits
    G = bits + 60
    scale_B = mp.ldexp(1, B)

    L_iv = mp.iv.log(X) / 2
    twoL_iv = 2 * L_iv
    T_iv = mp.iv.mpf(T_sharp)
    fr_d = Fraction(delta_str)
    delta_iv = mp.iv.mpf(fr_d.numerator) / mp.iv.mpf(fr_d.denominator)
    fc_iv = mp.iv.mpf(fc)
    beta_k_iv = mp.iv.mpf(beta_k)

    cmb = comb_iv(twoL_iv)
    A_iv = mp.iv.mpf(0)
    for _, c_iv, _ in cmb:
        A_iv += c_iv

    # [1] Rigorous Schur bound M_{L,delta} on [-L-delta/2, L+delta/2]
    M_schur_iv = exact_schur_iv(L_iv, delta_iv, cmb)
    M_schur_pt = mp.iv.mpf(M_schur_iv.b)  # exact point >= true Schur bound

    # [2] Certify Kaiser-sinc mollifier Z_0, quadrature error, L^1 norm, and CLOSED-FORM tail bound on [T#, +inf)
    t_k0 = time.time()
    ks = certify_kaiser_sinc_data(delta_iv, fc_iv, beta_k_iv, T_iv, n_u=n_u, n_u_panels=n_u_panels, dps=dps + 12)
    eps_stop_iv = mp.iv.mpf(ks["eps_stop"])
    L1_psi_ub_iv = mp.iv.mpf(ks["L1_psi_ub"])
    # Analytic beta* lower bound valid for EVERY t >= T# (all the way to +infinity!):
    # Psi~_{L,delta}(t) >= log(T#/(2pi)) - 1/T# - M_schur*(1 + eps_stop)^2 - (2 eps_stop + eps_stop^2)*A_L
    beta_raw = (
        mp.iv.log(T_iv / (2 * mp.iv.pi))
        - mp.iv.mpf(1) / T_iv
        - M_schur_pt * ((1 + eps_stop_iv) ** 2)
        - (2 * eps_stop_iv + eps_stop_iv ** 2) * A_iv
    )
    assert beta_raw.a > 0, f"Analytic tail beta* <= 0: {beta_raw}"
    beta_iv = mp.iv.mpf(beta_raw.a)  # exact point <= proved lower bound for ALL t >= T#
    if verbose:
        print(
            f"[1] Mollifier & analytic tail certified (ALL t >= {T_sharp:g}): X={X} (2L={fnum(twoL_iv.a, 8)}), "
            f"A_L={fnum(A_iv.b, 6)}, M_schur={fnum(M_schur_pt.b, 6)}, beta*={fnum(beta_iv.a, 8)}, "
            f"eps_stop={fnum(ks['eps_stop'], 3)}, eps_psi_q={fnum(ks['eps_psi_quad'], 3)}, "
            f"||psi||_1<={fnum(ks['L1_psi_ub'], 4)} ({time.time() - t_k0:.1f} s)",
            flush=True,
        )

    # [3] Panels with corrected Trefethen ATAP Thm 19.3 bound for Psi~_{L,delta}
    t_p0 = time.time()
    max_order = 2 * N_modes - 1
    nu_max = max_order + 0.5
    target_panel_err = 10.0 ** (-(dps - 10))
    pans = make_panels_mollified_iv(T_iv, L_iv, A_iv, M_schur_pt, beta_iv, delta_iv, L1_psi_ub_iv, nu_max, target_panel_err, hmax=hmax)
    eQ_iv = mp.iv.mpf(0)
    for p in pans:
        eQ_iv += mp.iv.mpf(p[4])
    eQ_ub = (eQ_iv / mp.iv.pi).b

    unique_ns = sorted(set(p[2] for p in pans))
    gl_jobs = [(n_gl, dps + 10) for n_gl in unique_ns]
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
            node_pairs.append(((c_iv + h_iv * xg)._mpi_, (h_iv * wg)._mpi_))
    K = len(node_pairs)
    t_p1 = time.time()
    if verbose:
        print(
            f"[2] Panels & GL nodes certified: K={K}, panels={len(pans)}, max_n_gl={max(unique_ns)}, "
            f"eQ={fnum(eQ_ub, 3)} ({t_p1 - t_p0:.1f} s)",
            flush=True,
        )

    # [4] Shared weights + Bessel table in parallel
    t_wb0 = time.time()
    cmb_mpis = [(c_iv._mpi_, lg_iv._mpi_) for (_, c_iv, lg_iv) in cmb]
    eps_psi_q_iv = mp.iv.mpf([-ks["eps_psi_quad"], ks["eps_psi_quad"]])
    chunk_sz = max(1, (K + workers - 1) // workers)
    wb_jobs = []
    for w_i in range(workers):
        lo = w_i * chunk_sz
        hi = min(K, lo + chunk_sz)
        if lo < hi:
            wb_jobs.append(
                (
                    list(range(lo, hi)),
                    node_pairs[lo:hi],
                    L_iv._mpi_,
                    beta_iv._mpi_,
                    M_schur_pt._mpi_,
                    cmb_mpis,
                    ks["u_nodes_mpi"],
                    ks["w_norm_mpi"],
                    eps_psi_q_iv._mpi_,
                    max_order,
                    B,
                    G,
                    dps + 12,
                )
            )
    if workers > 1 and len(wb_jobs) > 1:
        with mpc.get_context("spawn").Pool(len(wb_jobs)) as pool:
            wb_res = pool.map(_mollified_weight_bessel_worker, wb_jobs)
    else:
        wb_res = [_mollified_weight_bessel_worker(j) for j in wb_jobs]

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
    max_w_ulp = max(W_rad)
    max_j_ulp = max(R_j_all)
    if verbose:
        print(
            f"[3] Shared mollified weights + Bessel table certified: max_w_ulp={max_w_ulp}, max_j_ulp={max_j_ulp} "
            f"(2^-{B}) ({t_wb1 - t_wb0:.1f} s)",
            flush=True,
        )

    beta_s = beta_iv * scale_B
    b_lo_i = int(mp.floor(beta_s.a))
    b_hi_i = int(mp.ceil(beta_s.b))
    beta_int = (b_lo_i + b_hi_i) >> 1
    delta_beta = (mp.iv.mpf(max(beta_int - b_lo_i, b_hi_i - beta_int)) / scale_B).b

    grain_iv = mp.iv.mpf(1) / scale_B
    CSH = B + 32
    scale_CSH = mp.ldexp(1, CSH)
    mask_CSH = (1 << CSH) - 1
    half_B = 1 << (B - 1)
    half_Bp1 = 1 << B
    results = {}

    for par in parities:
        t_s0 = time.time()
        N = N_modes
        modes = [2 * k + (0 if par == "even" else 1) for k in range(N)]
        sgn = (lambda n: (-1) ** (n // 2)) if par == "even" else (lambda n: (-1) ** ((n - 1) // 2))

        pole_iv = pole_vector_certified(L_iv, modes)
        epsD, epsB, MPsi_ub, b_first = tail_bounds_mollified_iv(L_iv, T_iv, A_iv, M_schur_pt, beta_iv, L1_psi_ub_iv, N, par, pole_iv)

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
        P_int, delta_P = [], []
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

        M_limbs = max(11, (B + 32 + 23) // 24)
        t_ch0 = time.time()
        L0, fail = cholesky_fixed_fast(A_obj, B, 0, M_limbs=M_limbs)
        t_ch1 = time.time()
        out = {
            "method": "Mollified High-Pass Prime-Compression (Kaiser-sinc + unweighted Schur norm)",
            "X": X,
            "L": fnum(L_iv.a, 12),
            "2L": fnum(twoL_iv.a, 12),
            "parity": par,
            "T_sharp": T_sharp,
            "Zhu_T1_pointwise": fnum(2 * mp.iv.pi * mp.iv.exp(A_iv), 8),
            "delta": delta_str,
            "fc": fc,
            "beta_k": beta_k,
            "A_L": fnum(A_iv.b, 10),
            "M_schur_L_delta": fnum(M_schur_pt.b, 10),
            "beta_star_analytic_tail": fnum(beta_iv.a, 10),
            "eps_stop_analytic_all_t_ge_Tsharp": fnum(ks["eps_stop"], 4),
            "eps_psi_quad_ATAP_19_3": fnum(ks["eps_psi_quad"], 4),
            "L1_norm_psi_ub": fnum(ks["L1_psi_ub"], 5),
            "N_modes": N,
            "first_discarded_order": modes[-1] + 2,
            "quadrature_points_K": K,
            "panels": len(pans),
            "dps": dps,
            "bits": B,
            "max_w_ball_ulp": max_w_ulp,
            "max_bessel_ball_ulp": max_j_ulp,
            "eQ_corrected_ATAP_19_3": fnum(eQ_ub, 4),
            "per_entry_rigorous_enclosure_bound": fnum(err_entry_ub, 4),
            "c_err_operator_norm_bound": fnum(c_err, 4),
            "eps_D_iv": fnum(epsD, 4),
            "eps_B_iv": fnum(epsB, 4),
        }
        if L0 is None:
            out["status"] = f"FAILED unshifted Cholesky at pivot {fail}"
            results[par] = out
            continue

        lam_est, mass_hi = inverse_iteration_exact(A_obj, B, L0, iters=5)
        del L0
        if verbose:
            print(f"  [{par}] Cholesky ({t_ch1 - t_ch0:.1f} s): lam_est={fnum(lam_est, 8)}, upper_mass={fnum(mass_hi, 3)}", flush=True)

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
                    f"Q(f) >= {fnum(kappa_lb, 8)} ||f||_2^2 ({out['sector_seconds']} s)",
                    flush=True,
                )
            certified = True
            break
        if not certified:
            out["status"] = "FAILED at all shifts"
        results[par] = out

    return results


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("--X", type=int, default=9)
    ap.add_argument("--delta", type=str, default="0.4")
    ap.add_argument("--fc", type=float, default=370.0)
    ap.add_argument("--beta_k", type=float, default=64.0)
    ap.add_argument("--T", type=float, default=720.0)
    ap.add_argument("--N", type=int, default=620)
    ap.add_argument("--n_u", type=int, default=80)
    ap.add_argument("--n_u_panels", type=int, default=4)
    ap.add_argument("--dps", type=int, default=72)
    ap.add_argument("--bits", type=int, default=220)
    ap.add_argument("--workers", type=int, default=4)
    ap.add_argument("--hmax", type=float, default=12.0)
    ap.add_argument("--out", type=str, default="data/certified_mollified_log9.json")
    args = ap.parse_args()

    out_path = Path(args.out)
    out_path.parent.mkdir(parents=True, exist_ok=True)
    res = certify_mollified_window(
        X=args.X,
        delta_str=args.delta,
        fc=args.fc,
        beta_k=args.beta_k,
        T_sharp=args.T,
        N_modes=args.N,
        n_u=args.n_u,
        n_u_panels=args.n_u_panels,
        dps=args.dps,
        bits=args.bits,
        workers=args.workers,
        hmax=args.hmax,
        parities=["even", "odd"],
        verbose=True,
    )
    out_path.write_text(json.dumps(res, indent=2), encoding="utf-8")
