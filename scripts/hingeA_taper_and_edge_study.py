"""Hinge A Steps 1-3 investigation on X = 32 (and X = 16):
1. Reproduce the exact existing X = 32 hard-cutoff failure directions (m=21 at t=263.89, Delta=65,
   delta=1/2, beta=14) where 94% of the negative eigenvector sits at the hard truncation edge s = -64.
2. Move the edge Delta (e.g., 55, 60, 65, 70, 75, 80, 90, 100) to distinguish a truncation-edge effect
   from an interior obstruction.
3. Test the smooth-taper / interior + boundary-shell decomposition:
     |chi_0^(s)|^2 = phi(s)|chi_0^(s)|^2  +  (1 - phi(s))|chi_0^(s)|^2 * 1_{Delta0 < |s| <= Delta}
                     +  |chi_0^(s)|^2 * 1_{|s| > Delta}
   where phi(s) = 1 on |s| <= Delta0, smoothly decays on [Delta0, Delta] (C^1 raised cosine, C^2 quintic,
   and C^inf bump), and vanishes on |s| >= Delta.
   Measures the EXACT residual negative eigenvalue r_{X,m} of the tapered interior form vs:
     - eps_X * K_X (the boundary-shell multiplier bound, which overlaps only K_X <= 2*Delta/h_t = O(beta) times!),
     - S_lat(beta, a0) (the exact lattice stopband sum at Delta0, eliminating M completely!).
4. Also check the exact Paley-Wiener interior-peak mechanism: when a pointwise peak sits strictly inside
   (-Delta0, Delta0), how small is the actual negative eigenvalue r_{X,m} (in high-precision mpmath if
   needed to see below float64 1e-16 noise!)?
"""

from __future__ import annotations

import json
import math
from pathlib import Path

import numpy as np
from numpy.polynomial.legendre import leggauss
from scipy.linalg import eigh
from scipy.special import digamma, spherical_jn

from probe_tight_frame_gabor import kaiser_hat_unnorm, kaiser_norm_c0, prime_comb


def build_band_matrices(X: int, delta: float, beta: float, Delta: float, N: int, taper: str = "hard", Delta0: float | None = None):
    L = 0.5 * math.log(X)
    h_t = 2.0 * math.pi / delta
    c0, chi_max, c0_delta = kaiser_norm_c0(delta, beta, h_t)

    n_pan = max(14, int(math.ceil(2.0 * Delta / 5.0)))
    gx, gw = leggauss(36)
    edges = np.linspace(-Delta, Delta, n_pan + 1)
    s = np.concatenate([0.5 * (b - a0) * gx + 0.5 * (a0 + b) for a0, b in zip(edges[:-1], edges[1:])])
    ws = np.concatenate([0.5 * (b - a0) * gw for a0, b in zip(edges[:-1], edges[1:])])
    chi_sq = (c0 * kaiser_hat_unnorm(s, delta, beta)) ** 2

    if taper == "hard":
        phi = np.ones_like(s)
    else:
        assert Delta0 is not None and 0 < Delta0 < Delta
        ab = np.abs(s)
        u = np.clip((ab - Delta0) / (Delta - Delta0), 0.0, 1.0)
        if taper == "cos2":
            phi = np.cos(0.5 * math.pi * u) ** 2
        elif taper == "quintic":
            # C^2 smoothstep: 1 - (10 u^3 - 15 u^4 + 6 u^5)
            phi = 1.0 - (10.0 * u**3 - 15.0 * u**4 + 6.0 * u**5)
        elif taper == "cinf":
            phi = np.ones_like(u)
            mid = (u > 0.0) & (u < 1.0)
            um = u[mid]
            # Smooth C^inf transition: exp(-1/(1-u)) / (exp(-1/(1-u)) + exp(-1/u))
            e1 = np.exp(-1.0 / (1.0 - um))
            e2 = np.exp(-1.0 / um)
            phi[mid] = e1 / (e1 + e2)
            phi[u >= 1.0] = 0.0
        else:
            raise ValueError(taper)

    w_eff = chi_sq * phi
    K = len(s)
    ks = np.arange(N)
    J = np.array([spherical_jn(k, L * s) for k in range(N)])
    V = np.sqrt(2.0 * L * (2.0 * ks + 1.0))[:, None] * J
    wG = (ws * w_eff) / (2.0 * math.pi)
    G_mat = (V * wG[None, :]) @ V.T
    G_mat = 0.5 * (G_mat + G_mat.T)
    return {
        "L": L, "h_t": h_t, "c0": c0, "c0_delta": c0_delta, "s": s, "ws": ws,
        "chi_sq": chi_sq, "phi": phi, "w_eff": w_eff, "V": V, "G_mat": G_mat,
    }


def eval_band(data, cmb, tm: float, beta_sub: float = 0.0):
    s = data["s"]
    ws = data["ws"]
    w_eff = data["w_eff"]
    V = data["V"]
    t = tm + s
    P_val = np.zeros_like(t)
    for _, w, lg in cmb:
        P_val += 2.0 * w * np.cos(t * lg)
    Om_val = np.real(digamma(0.25 + 0.5j * t)) - math.log(math.pi)
    wW = (ws * w_eff * (Om_val - P_val - beta_sub)) / (2.0 * math.pi)
    W_mat = (V * wW[None, :]) @ V.T
    W_mat = 0.5 * (W_mat + W_mat.T)
    evals, evecs = eigh(W_mat)
    ev0 = float(evals[0])
    v0 = evecs[:, 0]
    h_sq = (V.T @ v0) ** 2
    prof = ws * w_eff * h_sq
    s_pk = float(s[int(np.argmax(prof))])
    Delta = float(np.max(np.abs(s)))
    frac_outer = float(np.sum(prof[np.abs(s) > 0.7 * Delta]) / max(1e-300, float(np.sum(prof))))
    # Also find largest beta_m at threshold 1e-14 (near float64 zero!) and 1e-12
    G_mat = data["G_mat"]
    betas = {}
    for tag, thr in [("1e-15", 1e-15), ("1e-13", 1e-13), ("1e-11", 1e-11)]:
        lo, hi = -1.0, 1.5
        for _ in range(26):
            mid = 0.5 * (lo + hi)
            if float(eigh(W_mat - mid * G_mat, eigvals_only=True)[0]) >= -thr:
                lo = mid
            else:
                hi = mid
        betas[tag] = round(lo, 4)
    return {
        "t_m": round(tm, 2),
        "min_eig_b0": float(f"{ev0:.3e}"),
        "s_pk": round(s_pk, 2),
        "t_pk": round(tm + s_pk, 2),
        "frac_outer_0.7D": round(frac_outer, 3),
        "betas": betas,
    }


def main():
    X = 32
    cmb = prime_comb(X)
    A_L = sum(2.0 * w for _, w, _ in cmb)
    om0 = float(np.real(digamma(0.25)) - math.log(math.pi))
    delta = 0.5
    beta = 14.0
    h_t = 2.0 * math.pi / delta
    test_ms = [20, 21, 24, 28, 33]  # t = 251.33, 263.89, 301.59, 351.86, 414.69

    # Experiment 1: Move the hard cutoff edge Delta from 56 (=2*beta/delta) up to 95
    print("=== [1] Moving Hard Cutoff Edge Delta on X=32 (delta=0.5, beta=14, 2*beta/delta=56) ===")
    edge_sweep = []
    for Delta, N in [(56.0, 220), (60.0, 230), (65.0, 245), (72.0, 265), (80.0, 290), (92.0, 325)]:
        data = build_band_matrices(X, delta, beta, Delta, N, taper="hard")
        # Also compute exact first zero Delta_zero = 2*sqrt(beta^2 + pi^2)/delta = 57.393
        recs = [eval_band(data, cmb, m * h_t) for m in test_ms]
        worst = min(recs, key=lambda r: r["min_eig_b0"])
        edge_sweep.append({"Delta": Delta, "N": N, "worst": worst, "bands": recs})
        print(
            f"  Delta={Delta:5.1f} (N={N}) | m=21(263.9): ev0={recs[1]['min_eig_b0']:+.2e} @ s={recs[1]['s_pk']:+.1f} (out={recs[1]['frac_outer_0.7D']:.2f}), "
            f"b(15/13/11)={recs[1]['betas']['1e-15']:+.3f}/{recs[1]['betas']['1e-13']:+.3f}/{recs[1]['betas']['1e-11']:+.3f} | "
            f"m=28(351.9): ev0={recs[3]['min_eig_b0']:+.2e} @ s={recs[3]['s_pk']:+.1f}"
        )

    # Experiment 2: Test exact first-zero truncation Delta_z1 = 2*sqrt(beta^2 + pi^2)/delta = 57.393
    # AND smooth tapers (cos2, quintic, cinf) with boundary shell [Delta0, Delta]
    Delta_z1 = 2.0 * math.sqrt(beta * beta + math.pi ** 2) / delta
    print(f"\n=== [2] First-Zero Truncation (Delta_z1={Delta_z1:.3f}) & Smooth Tapers on X=32 ===")
    taper_tests = []
    for label, taper, Delta0, Delta, N in [
        ("hard_at_first_zero", "hard", None, Delta_z1, 225),
        ("cos2_56_to_68", "cos2", 56.0, 68.0, 255),
        ("quintic_56_to_68", "quintic", 56.0, 68.0, 255),
        ("cinf_56_to_68", "cinf", 56.0, 68.0, 255),
        ("cos2_58_to_74", "cos2", 58.0, 74.0, 275),
        ("cos2_62_to_80", "cos2", 62.0, 80.0, 290),
        ("cos2_48_to_64", "cos2", 48.0, 64.0, 245),
        ("cos2_40_to_60", "cos2", 40.0, 60.0, 235),
    ]:
        data = build_band_matrices(X, delta, beta, Delta, N, taper=taper, Delta0=Delta0)
        recs = [eval_band(data, cmb, m * h_t) for m in test_ms]
        # Compute exact boundary-shell multiplier eps_X * K_X and lattice S_lat at Delta0!
        d_eff = Delta0 if Delta0 is not None else Delta
        a0 = 0.5 * delta * d_eff
        c0_d = data["c0_delta"]
        C_out = A_L + 0.2 - om0
        if a0 > beta:
            S_lat_a0 = 2.0 * (c0_d ** 2) * (1.0 / (a0 * a0 - beta * beta) + (1.0 / (2.0 * math.pi * beta)) * math.log((a0 + beta) / (a0 - beta)))
            E_shell_plus_stop = C_out * S_lat_a0
        else:
            # Below transition: compute exact sup_{|s|>=Delta0} |chi_0^(s)|^2 * K_X
            chi_d0 = float(data["c0"] * kaiser_hat_unnorm(np.array([d_eff]), delta, beta)[0])
            K_X = int(math.ceil(2.0 * (Delta - d_eff) / h_t)) + 2
            E_shell_plus_stop = C_out * (chi_d0 ** 2) * K_X

        taper_tests.append(
            {
                "label": label, "taper": taper, "Delta0": Delta0, "Delta": round(Delta, 3), "N": N,
                "E_shell_plus_stop": float(f"{E_shell_plus_stop:.3e}"),
                "bands": recs,
            }
        )
        min_ev0 = min(r["min_eig_b0"] for r in recs)
        min_b15 = min(r["betas"]["1e-15"] for r in recs)
        min_b13 = min(r["betas"]["1e-13"] for r in recs)
        print(
            f"  {label:20s} | E_shell+stop={E_shell_plus_stop:.2e} | "
            f"worst ev0={min_ev0:+.2e} | min_b(1e-15)={min_b15:+.4f}, min_b(1e-13)={min_b13:+.4f} | "
            f"m=21 ev0={recs[1]['min_eig_b0']:+.2e} @ s={recs[1]['s_pk']:+.1f} (out={recs[1]['frac_outer_0.7D']:.2f})"
        )

    # Experiment 3: Same smooth-taper check across ALL 14 bands m=20..33 of X=32 at cos2_58_to_74 AND cos2_48_to_64!
    print("\n=== [3] Full 14-Band Sweep (m=20..33) on X=32 with Smooth Tapers ===")
    full_taper = {}
    for label, Delta0, Delta, N in [("cos2_58_to_74", 58.0, 74.0, 275), ("cos2_48_to_64", 48.0, 64.0, 245)]:
        data = build_band_matrices(X, delta, beta, Delta, N, taper="cos2", Delta0=Delta0)
        recs = [eval_band(data, cmb, m * h_t) for m in range(20, 34)]
        min_ev0 = min(r["min_eig_b0"] for r in recs)
        min_b15 = min(r["betas"]["1e-15"] for r in recs)
        min_b13 = min(r["betas"]["1e-13"] for r in recs)
        worst = min(recs, key=lambda r: r["min_eig_b0"])
        full_taper[label] = {
            "min_ev0": float(f"{min_ev0:.3e}"),
            "worst_band": worst,
            "min_b_1e-15": min_b15,
            "min_b_1e-13": min_b13,
            "bands": recs,
        }
        print(
            f"  {label:15s}: worst ev0={min_ev0:+.2e} (at t={worst['t_m']}, s={worst['s_pk']:+.1f}, out={worst['frac_outer_0.7D']:.2f}) | "
            f"min_b(1e-15)={min_b15:+.4f}, min_b(1e-13)={min_b13:+.4f}"
        )

    Path("data/hingeA_taper_edge_X32.json").write_text(
        json.dumps({"edge_sweep": edge_sweep, "taper_tests": taper_tests, "full_14band_taper": full_taper}, indent=2),
        encoding="utf-8",
    )
    print("\nSaved data/hingeA_taper_edge_X32.json")


if __name__ == "__main__":
    main()
