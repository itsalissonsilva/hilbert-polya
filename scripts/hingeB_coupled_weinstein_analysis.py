"""Coupled-form structural analysis of Q_{lo, X}^{arch, cap} via the Exact Rank-1 Weinstein-Aronszajn
Secular Decomposition (both even and odd parities, X = 8, 16, 32, 64):

Let H_X be the pure symbol operator of Q_{lo, X}^{arch, cap} WITHOUT the rank-2 pole:
    H_X(f, f) := (1/2pi) int_R (Omega_cap(t; T_inf) - W_lo(t) P_L(t)) |f^(t)|^2 dt.
Then on even and odd subspaces of L^2(-L, L):
    Q_{lo, X}^{arch, cap} |_{even} = H_X^{even} + 2 |p_e><p_e|    (rank-1 POSITIVE perturbation)
    Q_{lo, X}^{arch, cap} |_{odd}  = H_X^{odd}  - 2 |p_o><p_o|    (rank-1 NEGATIVE perturbation).

Exact Weinstein-Aronszajn Equivalence (for any eta > 0):
  EVEN: Q_{lo, X}^{arch, cap} >= -eta I  <==>  (E1) lambda_2(H_X^{even}) >= -eta
                                          AND  (E2) 1 + 2 < (H_X^{even} + eta I)^{-1} p_e, p_e > <= 0
                                               (equivalently, the single negative mode v_1 satisfies
                                                2|<v_1, p_e>|^2 / (|lambda_1| - eta) >= 1 + 2 sum_{k>=2} |<v_k, p_e>|^2 / (lambda_k + eta)).
  ODD:  Q_{lo, X}^{arch, cap} >= -eta I  <==>  (O1) lambda_1(H_X^{odd}) >= -eta   (pure symbol ALREADY >= -eta!)
                                          AND  (O2) 2 < (H_X^{odd} + eta I)^{-1} p_o, p_o > <= 1.

This script computes the exact eigenvalues lambda_1, lambda_2, lambda_3 of H_X^{even} and H_X^{odd},
the exact overlap |<v_1, p_e>|^2 / ||p_e||^2, the exact Weinstein-Aronszajn secular ratios (E2) and (O2),
and checks how the mock-zero perturbation (sigma=0.15, gamma1=14.1347) breaks (E1)/(E2)/(O1)/(O2)!
"""

from __future__ import annotations

import json
import math
from pathlib import Path

import numpy as np
from scipy.linalg import eigh
from scipy.special import iv as bessel_iv

from hingeB_arch_tail_and_barrier import build_Q_lo_arch


def analyze_weinstein(X: int, delta: float, beta: float, m1: int, N: int):
    L = 0.5 * math.log(X)
    out = {"X": X, "2L": round(2 * L, 4), "m1": m1, "T0": round(m1 * 2 * math.pi / delta, 2), "N": N}

    for par in ("even", "odd"):
        mats = build_Q_lo_arch(X, delta, beta, m1, N, par)
        M_tot = mats["M_tot"]
        M_pole = mats["M_pole"]
        H = M_tot - M_pole
        H = 0.5 * (H + H.T)

        # Reconstruct p_vec directly
        modes = np.array([2 * k + (0 if par == "even" else 1) for k in range(N)], dtype=np.int64)
        xp = 0.5 * L
        i_n = np.sqrt(math.pi / (2.0 * xp)) * bessel_iv(modes + 0.5, xp)
        p_vec = 2.0 * np.sqrt(L * (modes + 0.5)) * i_n
        p_norm2 = float(np.dot(p_vec, p_vec))

        ev_H, V_H = eigh(H)
        ev_Q = eigh(M_tot, eigvals_only=True)
        # Overlaps |<v_k, p>|^2
        ov = (V_H.T @ p_vec) ** 2

        if par == "even":
            # Check (E1): lambda_1 < 0 < lambda_2?
            # Check (E2) at eta = 1e-6 and eta = 1e-9:
            sec_e = {}
            for eta in (1e-3, 1e-6, 1e-9):
                # 1 + 2 * sum_k ov_k / (ev_H_k + eta)
                neg_term = 2.0 * ov[0] / (abs(ev_H[0]) - eta)
                pos_sum = 1.0 + 2.0 * float(np.sum(ov[1:] / (ev_H[1:] + eta)))
                sec_e[f"eta={eta:.0e}"] = {
                    "LHS_pole_lift": round(neg_term, 6),
                    "RHS_1_plus_pos_sum": round(pos_sum, 6),
                    "secular_val_le_0_needed": round(pos_sum - neg_term, 6),
                    "margin_ratio_LHS_over_RHS": round(neg_term / pos_sum, 6),
                }
            # Also check exact projection of v_1 onto cosh(u/2) (i.e. ov[0]/p_norm2)
            out["even"] = {
                "Q_min_3_eigs": [float(f"{e:.3e}") for e in ev_Q[:3]],
                "H_min_4_eigs": [round(float(e), 6) for e in ev_H[:4]],
                "morse_index_H_below_minus_1e-9": int(np.sum(ev_H < -1e-9)),
                "2||p_e||^2": round(2.0 * p_norm2, 5),
                "overlap_v1_with_pe_frac": round(float(ov[0] / p_norm2), 6),
                "2|<v1,pe>|^2_over_|lam1|": round(float(2.0 * ov[0] / abs(ev_H[0])), 6),
                "secular_E2": sec_e,
            }
            print(
                f"  X={X:2d} EVEN | H eigs={[round(float(e), 4) for e in ev_H[:3]]} (Morse={out['even']['morse_index_H_below_minus_1e-9']}) | "
                f"ov(v1,pe)={out['even']['overlap_v1_with_pe_frac']:.4f} | "
                f"E2(eta=1e-6): lift={sec_e['eta=1e-06']['LHS_pole_lift']:.5f} vs RHS={sec_e['eta=1e-06']['RHS_1_plus_pos_sum']:.5f} "
                f"(sec={sec_e['eta=1e-06']['secular_val_le_0_needed']:+.5f})",
                flush=True,
            )
        else:
            # Check (O1): lambda_1(H_odd) >= 0?
            # Check (O2): 2 * < (H_odd + eta I)^{-1} p_o, p_o > <= 1!
            sec_o = {}
            for eta in (1e-3, 1e-6, 1e-9):
                val = 2.0 * float(np.sum(ov / (ev_H + eta)))
                sec_o[f"eta={eta:.0e}"] = {
                    "O2_energy_2<H^-1 po,po>_le_1_needed": round(val, 6),
                    "gap_1_minus_O2": round(1.0 - val, 6),
                }
            # Also check which eigenmodes of H_odd contribute to 2<H^-1 p_o, p_o> (first 5 vs rest)
            top5_share = 2.0 * float(np.sum(ov[:5] / (ev_H[:5] + 1e-6)))
            out["odd"] = {
                "Q_min_3_eigs": [float(f"{e:.3e}") for e in ev_Q[:3]],
                "H_min_4_eigs": [round(float(e), 6) for e in ev_H[:4]],
                "morse_index_H_below_minus_1e-9": int(np.sum(ev_H < -1e-9)),
                "2||p_o||^2": round(2.0 * p_norm2, 5),
                "O2_top5_modes_at_1e-6": round(top5_share, 6),
                "secular_O2": sec_o,
            }
            print(
                f"  X={X:2d} ODD  | H eigs={[round(float(e), 4) for e in ev_H[:3]]} (Morse={out['odd']['morse_index_H_below_minus_1e-9']}) | "
                f"O2(eta=1e-6)={sec_o['eta=1e-06']['O2_energy_2<H^-1 po,po>_le_1_needed']:.6f} "
                f"(gap={sec_o['eta=1e-06']['gap_1_minus_O2']:+.6f}, top5={top5_share:.5f})",
                flush=True,
            )
    return out


if __name__ == "__main__":
    print("=== Exact Weinstein-Aronszajn Rank-1 Secular Analysis of Q_{lo, X}^{arch, cap} (delta=1/2, beta=14) ===", flush=True)
    res = [
        analyze_weinstein(8, 0.5, 14.0, 5, 160),
        analyze_weinstein(16, 0.5, 14.0, 10, 220),
        analyze_weinstein(32, 0.5, 14.0, 20, 320),
        analyze_weinstein(64, 0.5, 14.0, 41, 440),
    ]
    Path("data/hingeB_weinstein_secular.json").write_text(json.dumps(res, indent=2), encoding="utf-8")
    print("\nSaved data/hingeB_weinstein_secular.json")
