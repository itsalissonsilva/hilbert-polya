"""Diagnose the exact in-band mechanism on X = 32 with narrower beta = O(log X) windows:
1. Sweep delta in {0.4, 0.5, 0.6, 0.8} and beta in {10, 12, 14, 16} on X = 32,
   reporting the 3 quantities strictly separately:
     (Q1) Aggregate lattice stopband leakage E_stop^lat (independent of M!)
     (Q2) Finite Legendre compression error eta_comp
     (Q3) Actual in-band lower bound:
          - worst_eig(beta_m = 0) across t_m in [200, 410] and [240, 410]
          - beta_m at matched floor eta_in = E_stop^lat / 10 AND at eta_in = 1e-12 AND at eta_in = 1e-15 (essentially 0!)
          - frequency localization of the worst in-band eigenvector!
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


def probe_X32_mechanism():
    X = 32
    L = 0.5 * math.log(X)
    cmb = prime_comb(X)
    A_L = sum(2.0 * w for _, w, _ in cmb)
    om0 = float(np.real(digamma(0.25)) - math.log(math.pi))
    kappa = 1.15
    gamma = 1e-4

    configs = [
        (0.4, 10.0, 220),
        (0.4, 12.0, 260),
        (0.4, 14.0, 295),
        (0.5, 10.0, 185),
        (0.5, 12.0, 215),
        (0.5, 14.0, 245),
        (0.6, 12.0, 180),
        (0.6, 14.0, 200),
        (0.6, 16.0, 225),
        (0.8, 14.0, 160),
    ]

    out = []
    for delta, beta, N in configs:
        h_t = 2.0 * math.pi / delta
        c0, chi_max, c0_delta = kaiser_norm_c0(delta, beta, h_t)
        a = kappa * beta
        Delta = 2.0 * a / delta

        # (1) Aggregate lattice stopband leakage (independent of M!)
        S_lat = 2.0 * (c0_delta ** 2) * (
            1.0 / (a * a - beta * beta) + (1.0 / (2.0 * math.pi * beta)) * math.log((a + beta) / (a - beta))
        )
        C_out = A_L + 1.0 - om0
        E_stop_lat = C_out * S_lat

        # (2) Finite Legendre compression error delta_pass^2(N)
        x = L * Delta
        log_jN = N * math.log(x) - sum(math.log(2 * k + 1) for k in range(1, N + 1))
        dpass_sq = (Delta / math.pi) * (chi_max ** 2) * (2 * L * (2 * N + 1)) * math.exp(2.0 * log_jN)
        M_in = 5.0 + A_L + 1.0
        eta_comp = (M_in + (M_in ** 2) / gamma) * dpass_sq

        n_pan = max(12, int(math.ceil(2.0 * Delta / 6.0)))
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

        m1 = int(math.ceil(180.0 / h_t))
        m2 = int(math.floor(410.0 / h_t))
        bands = []
        worst_vec_info = None
        worst_ev_ge240 = 1e9
        for m in range(m1, m2 + 1):
            tm = m * h_t
            t = tm + s
            P_val = np.zeros(K)
            for _, w, lg in cmb:
                P_val += 2.0 * w * np.cos(t * lg)
            Om_val = np.real(digamma(0.25 + 0.5j * t)) - math.log(math.pi)
            wW = (ws * chi_sq * (Om_val - P_val)) / (2.0 * math.pi)
            W_mat = (V * wW[None, :]) @ V.T
            W_mat = 0.5 * (W_mat + W_mat.T)

            evals, evecs = eigh(W_mat)
            ev0 = float(evals[0])
            # Check beta_m at THREE thresholds: 1e-15 (strict PSD!), 1e-12, and matched=E_stop_lat/100
            beta_by_thr = {}
            for tag, thr in [("1e-15", 1e-15), ("1e-12", 1e-12), ("matched", max(1e-14, E_stop_lat / 100.0))]:
                lo_b, hi_b = -1.5, 2.0
                for _ in range(26):
                    mid = 0.5 * (lo_b + hi_b)
                    if float(eigh(W_mat - mid * G_mat, eigvals_only=True)[0]) >= -thr:
                        lo_b = mid
                    else:
                        hi_b = mid
                beta_by_thr[tag] = round(lo_b, 4)

            if tm >= 240.0 and ev0 < worst_ev_ge240:
                worst_ev_ge240 = ev0
                v0 = evecs[:, 0]
                # Frequency profile |h_hat(s)|^2 = |(V^T v0)(s)|^2
                h_hat_sq = (V.T @ v0) ** 2
                w_prof = ws * chi_sq * h_hat_sq
                s_peak = float(s[int(np.argmax(w_prof))])
                s_rms = math.sqrt(float(np.sum(w_prof * s * s) / max(1e-300, float(np.sum(w_prof)))))
                frac_outer = float(np.sum(w_prof[np.abs(s) > 0.7 * Delta]) / max(1e-300, float(np.sum(w_prof))))
                worst_vec_info = {
                    "t_m": round(tm, 2),
                    "min_eig_beta0": float(f"{ev0:.3e}"),
                    "weighted_s_peak": round(s_peak, 2),
                    "weighted_s_rms": round(s_rms, 2),
                    "frac_weight_abs_s_gt_0.7Delta": round(frac_outer, 4),
                    "t_peak": round(tm + s_peak, 2),
                }

            bands.append({"m": m, "t_m": round(tm, 2), "ev0": float(f"{ev0:.3e}"), **beta_by_thr})

        def onset_for(tag):
            for idx in range(len(bands)):
                if all(b[tag] > 0.0 for b in bands[idx:]):
                    return bands[idx]["t_m"]
            return None

        min_b15_240 = min(b["1e-15"] for b in bands if b["t_m"] >= 240.0)
        min_b12_240 = min(b["1e-12"] for b in bands if b["t_m"] >= 240.0)
        min_bm_240 = min(b["matched"] for b in bands if b["t_m"] >= 240.0)
        min_b12_220 = min(b["1e-12"] for b in bands if b["t_m"] >= 220.0)
        rec = {
            "delta": delta,
            "beta": beta,
            "h_t": round(h_t, 4),
            "Delta": round(Delta, 2),
            "N": N,
            "Q1_E_stop_lat": float(f"{E_stop_lat:.3e}"),
            "Q2_eta_comp": float(f"{eta_comp:.3e}"),
            "Q3_worst_ev0_ge240": float(f"{worst_ev_ge240:.3e}"),
            "Q3_onset_1e-15": onset_for("1e-15"),
            "Q3_onset_1e-12": onset_for("1e-12"),
            "Q3_onset_matched": onset_for("matched"),
            "Q3_min_beta_1e-15_ge240": min_b15_240,
            "Q3_min_beta_1e-12_ge240": min_b12_240,
            "Q3_min_beta_matched_ge240": min_bm_240,
            "Q3_min_beta_1e-12_ge220": min_b12_220,
            "worst_eigenvector_ge240": worst_vec_info,
            "bands": bands,
        }
        out.append(rec)
        print(
            f"d={delta:.1f} b={beta:4.1f} D={Delta:5.1f} N={N:3d} | "
            f"(1) E_stop={E_stop_lat:.2e} | (2) comp={eta_comp:.1e} | "
            f"(3) ev0>={worst_ev_ge240:+.2e} | onset(15/12/m)={rec['Q3_onset_1e-15']}/{rec['Q3_onset_1e-12']}/{rec['Q3_onset_matched']} | "
            f"min_b>=240(15/12/m)={min_b15_240:+.3f}/{min_b12_240:+.3f}/{min_bm_240:+.3f} | "
            f"vec@t={worst_vec_info['t_m']}: s_pk={worst_vec_info['weighted_s_peak']:+.1f} (t_pk={worst_vec_info['t_peak']:.1f}, out0.7D={worst_vec_info['frac_weight_abs_s_gt_0.7Delta']:.2f})",
            flush=True,
        )
    Path("data/X32_inband_mechanism.json").write_text(json.dumps(out, indent=2), encoding="utf-8")


if __name__ == "__main__":
    probe_X32_mechanism()
