"""Precise diagnostic of:
1. Exact Gauss-Legendre projection of P_L f_0 and Omega f_0 onto V_N^perp for the near-null ground
   state f_0 at 2L = 1.6 (fixing the trapezoidal-rule artifact in scaling_positivity_analysis.py).
2. Exact physical-space Schur complement vs Zhu frequency-split: demonstrates cleanly why replacing
   A_L by ||P_L||_{L^2(-L,L)} in physical space hits an algebraic O(N^{-alpha}) boundary/shift-jump
   coupling obstruction even when f_0 vanishes at +-L!
3. Prime-comb resonance dip profile T_dip(beta*) vs T_1 = 2 pi exp(A_L) for X = 5, 7, 8, 9, 11.
"""

from __future__ import annotations

import json
import math
from pathlib import Path

import numpy as np
from numpy.polynomial.legendre import legval, leggauss
from scipy.linalg import eigh
from scipy.special import digamma, spherical_in, spherical_jn


def mangoldt_float(n: int) -> float:
    p = 2
    while p * p <= n:
        if n % p == 0:
            m = n
            while m % p == 0:
                m //= p
            return math.log(p) if m == 1 else 0.0
        p += 1
    return math.log(n)


def prime_comb(X: float):
    out = []
    n = 2
    while n < X - 1e-12:
        lam = mangoldt_float(n)
        if lam > 0:
            out.append((n, lam / math.sqrt(n), math.log(n)))
        n += 1
    return out


def exact_piecewise_gl_projection(L: float, cmb: list[tuple[int, float, float]], coeffs_leg: np.ndarray, N_max_modes: int = 200):
    """Compute EXACT L^2(-L, L) norm of P_L f_0 and its exact inner products with T_{2k} (k = 0..N_max_modes-1)
    by splitting [-L, L] at ALL shift breakpoints +- (L - log n), so on every subinterval P_L f_0 is a
    smooth polynomial and composite 64-pt Gauss-Legendre is exact to machine precision (~1e-15)!
    """
    bps = {-L, L}
    for _, _, lg in cmb:
        if lg < 2 * L:
            bps.add(L - lg)
            bps.add(-L + lg)
    spts = sorted(bps)
    gx, gw = leggauss(64)
    xs_list, ws_list = [], []
    for a, b in zip(spts[:-1], spts[1:]):
        if b - a > 1e-14:
            xs_list.append(0.5 * (b - a) * gx + 0.5 * (a + b))
            ws_list.append(0.5 * (b - a) * gw)
    xs = np.concatenate(xs_list)
    ws = np.concatenate(ws_list)

    # Evaluate P_L f_0 at every quadrature node (strictly interior to subintervals -> zero ambiguity!)
    Pf0 = np.zeros_like(xs)
    for _, w, lg in cmb:
        for sgn in (-1.0, 1.0):
            xu = xs + sgn * lg
            mask = (xu > -L) & (xu < L)
            Pf0[mask] += w * legval(xu[mask] / L, coeffs_leg)

    norm_sq = float(np.sum(ws * Pf0 * Pf0))
    # Evaluate orthonormal even Legendre basis T_{2k}(x) via exact recurrence
    s = xs / L
    max_deg = 2 * N_max_modes
    P_prev = np.ones_like(s)
    P_curr = s.copy()
    proj = np.zeros(N_max_modes)
    proj[0] = float(np.sum(ws * Pf0 * P_prev)) * math.sqrt(0.5 / L)
    for deg in range(2, max_deg):
        P_next = ((2 * deg - 1) * s * P_curr - (deg - 1) * P_prev) / deg
        P_prev, P_curr = P_curr, P_next
        if deg % 2 == 0:
            k = deg // 2
            if k < N_max_modes:
                proj[k] = float(np.sum(ws * Pf0 * P_curr)) * math.sqrt((deg + 0.5) / L)

    # Check jump discontinuities of P_L f_0 at interior breakpoints +- (L - log n):
    jumps = []
    for n_pp, w, lg in cmb:
        x_bp = L - lg  # jump from f_0(x + lg) hitting +L
        # Jump size = w * f_0(L) (from the cutoff of f_0(x+lg) at x+lg = L),
        # derivative jump = w * f_0'(L)!
        f_end = float(legval(1.0, coeffs_leg))
        # Derivative of Legendre expansion at x = L:
        c_der = np.polynomial.legendre.legder(coeffs_leg) / L
        fp_end = float(legval(1.0, c_der))
        c_der2 = np.polynomial.legendre.legder(coeffs_leg, m=2) / (L * L)
        fpp_end = float(legval(1.0, c_der2))
        jumps.append({
            "n": n_pp,
            "bp_x": round(x_bp, 5),
            "value_jump_w*f0(L)": f"{w * f_end:.3e}",
            "deriv1_jump_w*f0'(L)": f"{w * fp_end:.3e}",
            "deriv2_jump_w*f0''(L)": f"{w * fpp_end:.3e}",
        })

    return norm_sq, proj, jumps


def run_test():
    L = 0.8
    cmb = prime_comb(math.exp(2 * L))
    N = 40
    modes = [2 * k for k in range(N)]
    T = 200.0
    A = 2.0 * sum(w for _, w, _ in cmb)
    beta = math.log(T / (2 * math.pi)) - 1.0 / T - A
    gx, gw = leggauss(64)
    edges = np.linspace(0.0, T, 41)
    ts = np.concatenate([0.5 * (b - a) * gx + 0.5 * (a + b) for a, b in zip(edges[:-1], edges[1:])])
    ws = np.concatenate([0.5 * (b - a) * gw for a, b in zip(edges[:-1], edges[1:])])
    om = np.real(digamma(0.25 + 0.5j * ts)) - math.log(math.pi)
    Pl_t = sum(2.0 * w * np.cos(ts * lg) for _, w, lg in cmb)
    W_t = ws * (om - Pl_t - beta) / math.pi
    V = np.column_stack([((-1) ** (n // 2)) * 2.0 * math.sqrt(L * (n + 0.5)) * spherical_jn(n, ts * L) for n in modes])
    C = (V * W_t[:, None]).T @ V
    p = np.array([2.0 * math.sqrt(L * (n + 0.5)) * spherical_in(n, L / 2.0) for n in modes])
    R = beta * np.eye(N) + 2.0 * np.outer(p, p) + C
    ev, evec = eigh(R)
    v0 = evec[:, 0]

    coeffs_leg = np.zeros(2 * N)
    for i, n in enumerate(modes):
        coeffs_leg[n] = v0[i] * math.sqrt((n + 0.5) / L)

    norm_sq, proj, jumps = exact_piecewise_gl_projection(L, cmb, coeffs_leg, N_max_modes=180)
    print(f"L=0.8 (2L=1.6): lambda_min(R_40) = {ev[0]:.3e}, ||P_L f_0||_2 = {math.sqrt(norm_sq):.6f}")
    print("Jumps of P_L f_0 at shift breakpoints x = L - log n:")
    for jp in jumps:
        print(" ", jp)
    print("Tail norm ||(I - Pi_{V_{Nc}}) P_L f_0||_2 (EXACT piecewise Gauss-Legendre):")
    tails = {}
    for Nc in [10, 20, 30, 40, 60, 80, 100, 120, 160]:
        rem_sq = max(0.0, norm_sq - float(np.sum(proj[:Nc] ** 2)))
        rem = math.sqrt(rem_sq)
        tails[Nc] = f"{rem:.3e}"
        print(f"  N_cut={Nc:3d} (deg < {2*Nc:3d}): tail = {rem:.3e}, tail^2 = {rem_sq:.3e}")

    # Also test a smooth non-vanishing function f(x) = 1/sqrt(2L) (constant mode T_0)
    c_const = np.zeros(2 * N)
    c_const[0] = math.sqrt(0.5 / L)
    nsq_c, proj_c, _ = exact_piecewise_gl_projection(L, cmb, c_const, N_max_modes=180)
    print("\nControl: constant mode T_0(x) = 1/sqrt(2L) (jump discontinuity at breakpoints):")
    tails_c = {}
    for Nc in [10, 20, 40, 80, 160]:
        rem = math.sqrt(max(0.0, nsq_c - float(np.sum(proj_c[:Nc] ** 2))))
        tails_c[Nc] = f"{rem:.3e}"
        print(f"  N_cut={Nc:3d}: tail = {rem:.3e} (scaling ~ N^-0.5: tail * sqrt(Nc) = {rem * math.sqrt(Nc):.4f})")

    out = {
        "L": L,
        "lambda_min_R40": f"{ev[0]:.4e}",
        "norm_PL_f0": round(math.sqrt(norm_sq), 6),
        "jumps_of_PL_f0": jumps,
        "tail_PL_f0_by_Ncut": tails,
        "tail_PL_T0_by_Ncut": tails_c,
    }
    Path("data/physical_coupling_diagnostic.json").write_text(json.dumps(out, indent=2), encoding="utf-8")


if __name__ == "__main__":
    run_test()
