"""Hinge A Step 4: Test uniform analytic intermediate-band bounds across the FULL range [T_0(X), T_quad(X)]
on X = 16, 32, 64 (including extreme prime-alignment frequencies t = 281.03, 480.43, 1178.65, 1550.15,
2773.80, 3470.79) and test candidate uniform analytic upper bounds on the band-compressed prime operator
  B_m^prime := C_{chi_0}^* P_L^{(t_m)} C_{chi_0}  vs  Omega(t_m) C_{chi_0}^* C_{chi_0}:

Candidate analytic bounds tested (and falsified / compared against exact band spectrum):
  1. Unweighted Schur / triangle bound on P_L^{(t_m)} on [-L', L']: gives M_{L,delta}^{Schur} ~ 2*sqrt(X) (independent of t_m -> fails for t_m < T_quad).
  2. Windowed Hilbert-Schmidt (Frobenius) bound on C_{chi_0}^* P_L^{(t_m)} C_{chi_0}:
       ||C^* P_L^{(t_m)} C||_2 <= ||C^* P_L^{(t_m)} C||_HS = sqrt(Tr((C^* P_L^{(t_m)} C)^2)).
     Does the Hilbert-Schmidt norm stay below Omega(t_m) * ||C^* C||_2? (No! Because C^* C has rank ~ L*Delta/pi ~ 20-50, HS norm picks up sqrt(rank) factor!)
  3. Direct spectral test of the actual band-compressed prime operator Lambda_m and band Weil margin beta_m
     at the WORST known prime-phase alignments in [T_0(X), T_quad(X)] for X = 16, 32, 64!
     Specifically checks whether ANY extreme alignment inside [T_0(X), T_quad(X)] breaks beta_m > 0
     (and at what frequency t_m, if any, a witness exists!).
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


def eval_uniform_candidates(X: int, delta: float, beta: float, Delta: float, N: int, t_list: list[float]):
    L = 0.5 * math.log(X)
    h_t = 2.0 * math.pi / delta
    c0, chi_max, c0_delta = kaiser_norm_c0(delta, beta, h_t)
    cmb = prime_comb(X)
    A_L = sum(2.0 * w for _, w, _ in cmb)

    n_pan = max(14, int(math.ceil(2.0 * Delta / 5.0)))
    gx, gw = leggauss(36)
    edges = np.linspace(-Delta, Delta, n_pan + 1)
    s = np.concatenate([0.5 * (b - a0) * gx + 0.5 * (a0 + b) for a0, b in zip(edges[:-1], edges[1:])])
    ws = np.concatenate([0.5 * (b - a0) * gw for a0, b in zip(edges[:-1], edges[1:])])
    chi_sq = (c0 * kaiser_hat_unnorm(s, delta, beta)) ** 2
    K = len(s)
    ks = np.arange(N)
    J = np.array([spherical_jn(k, L * s) for k in range(N)])
    V = np.sqrt(2.0 * L * (2.0 * ks + 1.0))[:, None] * J
    wG = (ws * chi_sq) / (2.0 * math.pi)
    G_mat = (V * wG[None, :]) @ V.T
    G_mat = 0.5 * (G_mat + G_mat.T)
    g_norm = float(eigh(G_mat, eigvals_only=True)[-1])
    g_tr = float(np.trace(G_mat))

    # Also compute exact Schur norm of P_L on [-L', L'] (L' = L + delta/2)
    Lp = L + 0.5 * delta
    pts = {-Lp, Lp}
    for _, _, lg in cmb:
        if -Lp + lg <= Lp:
            pts.add(-Lp + lg)
        if Lp - lg >= -Lp:
            pts.add(Lp - lg)
    spts = sorted(pts)
    M_schur = max(
        sum(w * ((1 if 0.5 * (a + b) - lg >= -Lp else 0) + (1 if 0.5 * (a + b) + lg <= Lp else 0)) for _, w, lg in cmb)
        for a, b in zip(spts[:-1], spts[1:])
    )

    # Also compute the exact L^2 mean-square average of P_L(t_m + s) weighted by chi_0^(s)^2:
    #   avg_P2(t_m) = int |chi_0^(s)|^2 P_L(t_m + s)^2 ds / int |chi_0^(s)|^2 ds
    norm_chi2 = float(np.sum(ws * chi_sq))

    rows = []
    for tm in t_list:
        t = tm + s
        P_val = np.zeros(K)
        for _, w, lg in cmb:
            P_val += 2.0 * w * np.cos(t * lg)
        Om_val = np.real(digamma(0.25 + 0.5j * t)) - math.log(math.pi)
        om_c = float(np.real(digamma(0.25 + 0.5j * tm)) - math.log(math.pi))
        P_pt = float(sum(2.0 * w * math.cos(tm * lg) for _, w, lg in cmb))

        wP = (ws * chi_sq * P_val) / (2.0 * math.pi)
        P_mat = (V * wP[None, :]) @ V.T
        P_mat = 0.5 * (P_mat + P_mat.T)

        wW = (ws * chi_sq * (Om_val - P_val)) / (2.0 * math.pi)
        W_mat = (V * wW[None, :]) @ V.T
        W_mat = 0.5 * (W_mat + W_mat.T)

        # Candidate 2: Hilbert-Schmidt norm of P_mat vs G_mat
        hs_P = float(np.linalg.norm(P_mat, "fro"))
        # Normalized HS ratio: ||P_mat||_F / ||G_mat||_2  (upper bound on ||P_mat||_2 / ||G_mat||_2)
        hs_bound = hs_P / g_norm
        # Candidate 3: RMS of P_L in window: sqrt(int chi^2 P^2 / int chi^2)
        rms_P = math.sqrt(float(np.sum(ws * chi_sq * P_val * P_val)) / norm_chi2)
        # Candidate 4: Windowed average of P_L: int chi^2 P / int chi^2
        avg_P = float(np.sum(ws * chi_sq * P_val)) / norm_chi2

        # Exact Lambda_m and beta_m at matched threshold 1e-11
        lo_l, hi_l = 0.0, M_schur + 1.0
        for _ in range(26):
            mid = 0.5 * (lo_l + hi_l)
            if float(eigh(P_mat - mid * G_mat, eigvals_only=True)[-1]) <= 1e-11:
                hi_l = mid
            else:
                lo_l = mid
        lo_b, hi_b = -2.0, om_c
        for _ in range(26):
            mid = 0.5 * (lo_b + hi_b)
            if float(eigh(W_mat - mid * G_mat, eigvals_only=True)[0]) >= -1e-11:
                lo_b = mid
            else:
                hi_b = mid

        # Also check exact 2k-th trace moment bound: (Tr(P_mat^{2k}) / ||G_mat||^{2k})^{1/(2k)} for k=1,2,4
        peigs = eigh(P_mat, eigvals_only=True)
        op_P_over_G = float(np.max(np.abs(peigs))) / g_norm

        rec = {
            "t_m": round(tm, 2),
            "Omega_tm": round(om_c, 4),
            "P_L_pointwise_tm": round(P_pt, 4),
            "exact_Lambda_m": round(hi_l, 4),
            "exact_beta_m": round(lo_b, 4),
            "cand1_M_schur": round(M_schur, 4),
            "cand2_HS_over_Gnorm": round(hs_bound, 4),
            "cand3_rms_P_in_window": round(rms_P, 4),
            "cand4_avg_P_in_window": round(avg_P, 4),
            "op_P_over_Gnorm": round(op_P_over_G, 4),
        }
        rows.append(rec)
        print(
            f"  X={X:2d} t={tm:7.2f} | Om={om_c:5.3f}, P_pt={P_pt:+6.3f} | "
            f"Lam={hi_l:5.3f}, beta={lo_b:+6.3f} | Schur={M_schur:5.2f}, HS/G={hs_bound:6.2f}, rmsP={rms_P:5.3f}, avgP={avg_P:+6.3f}",
            flush=True,
        )
    return {"X": X, "2L": round(2 * L, 4), "A_L": round(A_L, 4), "M_schur": round(M_schur, 4), "g_norm": round(g_norm, 4), "g_tr": round(g_tr, 4), "rows": rows}


def find_worst_pointwise_peaks(X: int, t_lo: float, t_hi: float, n_pts: int = 40000):
    cmb = prime_comb(X)
    ts = np.linspace(t_lo, t_hi, n_pts)
    P = np.zeros_like(ts)
    for _, w, lg in cmb:
        P += 2.0 * w * np.cos(ts * lg)
    Om = np.real(digamma(0.25 + 0.5j * ts)) - math.log(math.pi)
    diff = P - Om
    # Pick top 5 separated peak locations
    order = np.argsort(-diff)
    peaks = []
    for idx in order:
        t0 = float(ts[idx])
        if all(abs(t0 - p) > 25.0 for p in peaks):
            peaks.append(t0)
            if len(peaks) >= 5:
                break
    return sorted(peaks)


if __name__ == "__main__":
    results = {}
    # X = 16: T_0 ~ 128, T_quad = 237.7, plus extreme peaks up to 1550
    peaks16 = find_worst_pointwise_peaks(16, 130.0, 1200.0)
    print(f"=== X=16 worst pointwise peaks in [130, 1200]: {[round(p, 2) for p in peaks16]} ===", flush=True)
    results["X=16"] = eval_uniform_candidates(16, 0.5, 14.0, 65.0, 210, sorted(set([150.0, 237.7, 281.03, 480.43, 1178.65] + peaks16)))

    # X = 32: T_0 ~ 256, T_quad = 2076.3
    peaks32 = find_worst_pointwise_peaks(32, 250.0, 2100.0, n_pts=60000)
    print(f"\n=== X=32 worst pointwise peaks in [250, 2100]: {[round(p, 2) for p in peaks32]} ===", flush=True)
    results["X=32"] = eval_uniform_candidates(32, 0.5, 14.0, 65.0, 245, sorted(set([281.03, 480.43, 1178.65, 1550.15, 2076.3] + peaks32)))

    # X = 64: T_0 ~ 512, T_quad = 36500 (scan worst peaks in [500, 10000])
    peaks64 = find_worst_pointwise_peaks(64, 500.0, 10000.0, n_pts=80000)
    print(f"\n=== X=64 worst pointwise peaks in [500, 10000]: {[round(p, 2) for p in peaks64]} ===", flush=True)
    results["X=64"] = eval_uniform_candidates(64, 0.5, 15.0, 70.0, 305, sorted(set([512.0, 1178.65, 2773.80, 3470.79, 8000.0] + peaks64)))

    Path("data/hingeA_uniform_band_test.json").write_text(json.dumps(results, indent=2), encoding="utf-8")
    print("\nSaved data/hingeA_uniform_band_test.json")
