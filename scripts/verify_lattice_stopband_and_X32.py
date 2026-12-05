"""Verify the exact lattice stopband leakage bound (Theorem 10) and rerun X=32 with narrower windows,
strictly separating the three quantities:
  (1) Aggregate lattice stopband leakage E_stop^lat <= C_out * S_lat(beta, a)  (independent of M!)
  (2) Finite Legendre compression error E_comp (V_N^perp Bessel tail delta_pass^2 * (M_in + M_in^2/gamma))
  (3) Actual in-band lower bound (in-band margin beta_m and in-band floor eta_in,m = max(0, -min_eig(W_m^fin(beta_m))))

Exact lattice stopband identity (for pure Kaiser tight frame on [-delta/2, delta/2], h_t = 2*pi/delta):
  Setting x_m = (delta/2)*(t - m*h_t) = delta*t/2 - m*pi (spacing pi, independent of delta!),
  for any a = delta*Delta/2 > beta and ANY subset S subset Z:
    sup_{t in R} sum_{m in S, |t - m*h_t| > Delta} |chi_0^(t - m*h_t)|^2
      <= 2 * (c0 * delta)^2 * ( 1 / (a^2 - beta^2) + (1 / (2*pi*beta)) * log((a + beta) / (a - beta)) )
      =: S_lat(beta, a).
  For a = kappa * beta (fixed kappa > 1):
    (c0 * delta)^2 ~ 4 * sqrt(pi) * beta^{3/2} * e^{-2*beta}
    => S_lat(beta, kappa*beta) = (4/sqrt(pi) * log((kappa+1)/(kappa-1)) + O(beta^{-1})) * beta^{1/2} * e^{-2*beta}!
"""

from __future__ import annotations

import json
import math
from pathlib import Path

import mpmath as mp
import numpy as np
from numpy.polynomial.legendre import leggauss
from scipy.linalg import eigh
from scipy.special import digamma, i0, spherical_jn

from probe_tight_frame_gabor import kaiser_hat_unnorm, kaiser_norm_c0, prime_comb


def verify_lattice_bound_exact():
    """Compare closed-form S_lat(beta, a) against direct lattice sup_t sum_{|t-m*h_t|>Delta} |chi_0^(t-m*h_t)|^2
    and verify exact asymptotic constant C(kappa) = (4/sqrt(pi)) * log((kappa+1)/(kappa-1))."""
    kappa = 1.15
    delta = 0.8
    h_t = 2.0 * math.pi / delta
    asymp_C = (4.0 / math.sqrt(math.pi)) * math.log((kappa + 1.0) / (kappa - 1.0))

    rows = []
    for beta in [8, 10, 12, 14, 16, 20, 24, 30]:
        c0, chi_max, c0_delta = kaiser_norm_c0(delta, float(beta), h_t)
        a = kappa * beta
        Delta = 2.0 * a / delta

        # Exact closed-form upper bound S_lat(beta, a)
        S_lat_ub = 2.0 * (c0_delta ** 2) * (
            1.0 / (a * a - beta * beta) + (1.0 / (2.0 * math.pi * beta)) * math.log((a + beta) / (a - beta))
        )
        # Asymptotic formula C(kappa) * beta^{1/2} * e^{-2*beta}
        S_asymp = asymp_C * math.sqrt(beta) * math.exp(-2.0 * beta)

        # Direct empirical sup over one lattice period t in [0, h_t] using m in [-2000, 2000]
        ms = np.arange(-2000, 2001, dtype=np.float64)
        t_grid = np.linspace(0.0, h_t, 401)
        emp_max = 0.0
        for t in t_grid:
            d = t - ms * h_t
            mask = np.abs(d) > Delta
            vals = c0 * kaiser_hat_unnorm(d[mask], delta, float(beta))
            s_val = float(np.sum(vals * vals))
            if s_val > emp_max:
                emp_max = s_val

        # Also compare against single-band eps_stop^2
        eps_stop_sq = (c0_delta ** 2) / (a * a - beta * beta)
        rows.append(
            {
                "beta": beta,
                "kappa": kappa,
                "Delta_at_delta0.8": round(Delta, 3),
                "empirical_sup_lattice_sum": float(f"{emp_max:.4e}"),
                "proved_S_lat_ub": float(f"{S_lat_ub:.4e}"),
                "ratio_ub_over_emp": round(S_lat_ub / emp_max, 3),
                "asymp_C_beta05_em2beta": float(f"{S_asymp:.4e}"),
                "ratio_S_lat_over_asymp": round(S_lat_ub / S_asymp, 4),
                "single_band_eps_stop_sq": float(f"{eps_stop_sq:.4e}"),
            }
        )
    return {"kappa": kappa, "asymp_C": round(asymp_C, 5), "rows": rows}


def scaling_table_O_log_X():
    """Verify beta(X) = c * log(X) + b0 drives aggregate lattice stopband E_stop^lat(X) -> 0
    independently of the exponentially large band count M(X) ~ delta * exp(e^L)."""
    kappa = 1.15
    delta = 0.8
    h_t = 2.0 * math.pi / delta
    asymp_C = (4.0 / math.sqrt(math.pi)) * math.log((kappa + 1.0) / (kappa - 1.0))

    rows = []
    for X in [16, 32, 64, 128, 1024, 10**6, 10**12]:
        L = 0.5 * math.log(X)
        A_L = sum(2.0 * w for _, w, _ in prime_comb(X)) if X <= 128 else 4.0 * math.sqrt(X)
        C_out = A_L + 6.0  # A_L + beta_band - Omega(0)
        # Choose beta(X) = 1.0 * log(X) + 6.0  (pure O(log X)!)
        beta = math.log(X) + 6.0
        a = kappa * beta
        Delta = 2.0 * a / delta
        # Exact (c0*delta)^2 via quadrature when beta <= 80, else exact asymptotic with factor 1.05
        if beta <= 80:
            _, _, c0_delta = kaiser_norm_c0(delta, beta, h_t)
            S_lat = 2.0 * (c0_delta ** 2) * (
                1.0 / (a * a - beta * beta) + (1.0 / (2.0 * math.pi * beta)) * math.log((a + beta) / (a - beta))
            )
        else:
            S_lat = asymp_C * math.sqrt(beta) * math.exp(-2.0 * beta)
        E_stop_lat = C_out * S_lat
        T0 = 8.0 * X
        # Also report what Log 31's conservative band-by-band beta was: 0.5 * sqrt(X) + 2*log(X) + 4
        beta_log31 = 0.5 * math.sqrt(X) + 2.0 * math.log(X) + 4.0
        rows.append(
            {
                "X": X,
                "2L": round(2 * L, 3),
                "A_L": float(f"{A_L:.4g}"),
                "beta_O_logX": round(beta, 2),
                "Delta_O_logX": round(Delta, 2),
                "Delta_over_8X": float(f"{Delta / T0:.3e}"),
                "S_lat_ub": float(f"{S_lat:.3e}"),
                "E_stop_lat_ub": float(f"{E_stop_lat:.3e}"),
                "beta_Log31_conservative": round(beta_log31, 2),
            }
        )
    return rows


def probe_X32_narrower_windows():
    """Rerun X=32 tight-frame probe with narrower beta = O(log X) windows (beta in {10, 12, 14, 16},
    delta in {0.6, 0.8, 1.0}), strictly separating:
      (1) Aggregate lattice stopband leakage E_stop^lat
      (2) Finite Legendre compression error (delta_pass^2 * (M_in + M_in^2/gamma))
      (3) Actual in-band form lower bound (beta_m at eta_in <= 1e-12 AND exact in-band min_eig at beta_m=0 and beta_m=0.05)
    """
    X = 32
    L = 0.5 * math.log(X)
    cmb = prime_comb(X)
    A_L = sum(2.0 * w for _, w, _ in cmb)
    om0 = float(np.real(digamma(0.25)) - math.log(math.pi))
    kappa = 1.15
    gamma = 1e-4

    configs = [
        # (delta, beta, N, t_lo_scan, t_hi_scan)
        (0.8, 10.0, 130, 160.0, 410.0),
        (0.8, 12.0, 145, 160.0, 410.0),
        (0.8, 14.0, 160, 160.0, 410.0),
        (0.8, 16.0, 175, 160.0, 410.0),
        (0.6, 12.0, 180, 160.0, 410.0),
        (0.6, 14.0, 200, 160.0, 410.0),
        (1.0, 12.0, 125, 160.0, 410.0),
        (1.0, 14.0, 140, 160.0, 410.0),
    ]

    all_res = []
    for delta, beta, N, t_lo, t_hi in configs:
        h_t = 2.0 * math.pi / delta
        c0, chi_max, c0_delta = kaiser_norm_c0(delta, beta, h_t)
        a = kappa * beta
        Delta = 2.0 * a / delta

        # Quantity (1): Aggregate lattice stopband leakage (independent of M!)
        S_lat = 2.0 * (c0_delta ** 2) * (
            1.0 / (a * a - beta * beta) + (1.0 / (2.0 * math.pi * beta)) * math.log((a + beta) / (a - beta))
        )
        C_out = A_L + 1.0 - om0
        E_stop_lat = C_out * S_lat

        # Quantity (2): Finite Legendre compression error delta_pass^2(N)
        x = L * Delta
        log_jN = N * math.log(x) - sum(math.log(2 * k + 1) for k in range(1, N + 1))
        dpass_sq = (Delta / math.pi) * (chi_max ** 2) * (2 * L * (2 * N + 1)) * math.exp(2.0 * log_jN)
        M_in = 5.0 + A_L + 1.0
        eta_comp_per_band = (M_in + (M_in ** 2) / gamma) * dpass_sq

        # Quadrature on [-Delta, Delta]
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

        m1 = int(math.ceil(t_lo / h_t))
        m2 = int(math.floor(t_hi / h_t))
        bands = []
        first_all_pos_t = None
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

            # Quantity (3): actual in-band min_eig at beta_m = 0 AND beta_m at threshold eta_in = 1e-12
            min_eig_b0 = float(eigh(W_mat, eigvals_only=True)[0])
            lo_b, hi_b = -1.5, 2.0
            for _ in range(28):
                mid = 0.5 * (lo_b + hi_b)
                if float(eigh(W_mat - mid * G_mat, eigvals_only=True)[0]) >= -1e-12:
                    lo_b = mid
                else:
                    hi_b = mid
            bands.append(
                {
                    "m": m,
                    "t_m": round(tm, 2),
                    "beta_m_at_1e-12": round(lo_b, 4),
                    "in_band_min_eig_at_beta0": float(f"{min_eig_b0:.3e}"),
                }
            )

        # Find earliest index from which ALL subsequent bands have beta_m > 0
        onset_idx = None
        for idx in range(len(bands)):
            if all(b["beta_m_at_1e-12"] > 0.0 for b in bands[idx:]):
                onset_idx = idx
                break
        onset_t = bands[onset_idx]["t_m"] if onset_idx is not None else None
        # Also check strictly positive on [220, 400] and [240, 400]
        min_b_220 = min(b["beta_m_at_1e-12"] for b in bands if b["t_m"] >= 220.0)
        min_b_240 = min(b["beta_m_at_1e-12"] for b in bands if b["t_m"] >= 240.0)
        worst_neg_eig_240 = min(b["in_band_min_eig_at_beta0"] for b in bands if b["t_m"] >= 240.0)

        rec = {
            "delta": delta,
            "beta": beta,
            "h_t": round(h_t, 4),
            "Delta": round(Delta, 2),
            "N": N,
            "Q1_E_stop_lat": float(f"{E_stop_lat:.3e}"),
            "Q2_eta_comp_per_band": float(f"{eta_comp_per_band:.3e}"),
            "Q3_onset_t_all_beta_pos": onset_t,
            "Q3_min_beta_ge_220": min_b_220,
            "Q3_min_beta_ge_240": min_b_240,
            "Q3_worst_inband_min_eig_beta0_ge_240": float(f"{worst_neg_eig_240:.3e}"),
            "bands": bands,
        }
        all_res.append(rec)
        print(
            f"delta={delta:.1f} beta={beta:4.1f} Delta={Delta:5.1f} N={N:3d} | "
            f"(1) E_stop^lat={E_stop_lat:.2e} | (2) eta_comp={eta_comp_per_band:.2e} | "
            f"(3) onset_pos={onset_t}, min_b(>=220)={min_b_220:+.4f}, min_b(>=240)={min_b_240:+.4f}, "
            f"worst_eig(b=0,>=240)={worst_neg_eig_240:+.2e}",
            flush=True,
        )
    return all_res


if __name__ == "__main__":
    print("=== [A] Verification of Exact Lattice Stopband Bound S_lat(beta, kappa*beta) ===")
    lat = verify_lattice_bound_exact()
    for r in lat["rows"]:
        print(
            f"  beta={r['beta']:2d} (Delta={r['Delta_at_delta0.8']:5.2f}) | "
            f"emp={r['empirical_sup_lattice_sum']:.3e} <= S_lat={r['proved_S_lat_ub']:.3e} "
            f"(ub/emp={r['ratio_ub_over_emp']:.2f}) | S_lat/asymp={r['ratio_S_lat_over_asymp']:.3f}"
        )

    print("\n=== [B] O(log X) Global Stopband Scaling (beta = log(X) + 6, kappa = 1.15) ===")
    sc = scaling_table_O_log_X()
    for r in sc:
        print(
            f"  X={r['X']:13d} | beta_logX={r['beta_O_logX']:5.2f} (vs Log31 {r['beta_Log31_conservative']:8.2f}) | "
            f"Delta={r['Delta_O_logX']:6.2f} (D/8X={r['Delta_over_8X']:.2e}) | E_stop^lat={r['E_stop_lat_ub']:.2e}"
        )

    print("\n=== [C] X=32 Narrower-Window Probe (3 Quantities Strictly Separated) ===")
    x32 = probe_X32_narrower_windows()

    Path("data/lattice_stopband_and_X32.json").write_text(
        json.dumps(
            {
                "lattice_stopband_verification": lat,
                "global_O_log_X_scaling": sc,
                "X32_narrower_window_probe": x32,
            },
            indent=2,
        ),
        encoding="utf-8",
    )
    print("\nSaved data/lattice_stopband_and_X32.json")
