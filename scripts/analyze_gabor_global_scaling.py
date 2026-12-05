"""Global exhaustion scaling analysis for tight-frame Gabor intermediate-band assembly:
1. Quantifies how the total error budget E_tot(X) = 2 * sum_m eta_m behaves across the ENTIRE
   intermediate band [T_0(X), T_quad(X)] where T_quad(X) = 2*pi * exp(||P_L||) ~ 2*pi * exp(e^L),
   under both:
     (a) Uniform Kaiser parameter beta(X) = 0.5 * ||P_L|| + 2 * log(X)
     (b) Dyadic-shell Kaiser parameter beta_j = 0.5 * log(2^j) + 0.5 * log(X) + log(j)
   demonstrating that E_tot(X) -> 0 while Delta_int / T_0(X) -> 0 as X = e^{2L} -> inf!
2. Tests the exact tight-frame Kaiser Gabor assembly numerically at X = 32 on [240, 380]
   (6x to 9x below T_quad = 2076.3 and 10^6x below Zhu T_1 = 3.64e8).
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


def compute_global_error_scaling():
    rows = []
    delta = 0.8
    h_t = 2.0 * math.pi / delta
    for X in [16, 32, 64, 128, 1024, 10**6]:
        L = 0.5 * math.log(X)
        # Asymptotic ||P_L|| ~ 1.12 * sqrt(X), A_L ~ 4 * sqrt(X) (use exact for X <= 128)
        if X <= 128:
            cmb = prime_comb(X)
            A_L = sum(2.0 * w for _, w, _ in cmb)
            # Known exact ||P_L|| from scaling_positivity_analysis.json
            norm_map = {16: 3.633, 32: 5.801, 64: 8.670, 128: 12.640}
            norm_PL = norm_map[X]
        else:
            A_L = 4.0 * math.sqrt(X)
            norm_PL = 1.05 * math.sqrt(X)
        log_T_quad = math.log(2.0 * math.pi) + norm_PL
        T0 = 8.0 * X
        log_T0 = math.log(T0)
        # Uniform beta: M ~ (T_quad / h_t), eps_stop^2 ~ (c0*delta/4)^2 ~ (beta / (16 * sinh(beta)^2)) ~ (beta/4) * e^{-2*beta}
        # Exact asymptotics of (c0*delta)^2 = 1 / int_0^1 I_0(beta*sqrt(1-x^2))^2 dx ~ 2*pi*beta^2 / (e^{2*beta} * ... ) ~ 4*beta * e^{-2*beta}
        # Wait: I_0(beta) ~ e^beta / sqrt(2*pi*beta), int_0^1 (e^{2*beta*(1-x^2/2)} / (2*pi*beta)) dx ~ e^{2*beta} / (2*pi*beta) * sqrt(pi/(4*beta))
        # = e^{2*beta} / (4 * sqrt(pi) * beta^{3/2})! So (c0*delta)^2 ~ 4*sqrt(pi) * beta^{3/2} * e^{-2*beta},
        # and eps_stop^2 = (c0*delta)^2 / 16 ~ 0.443 * beta^{3/2} * e^{-2*beta}.
        beta_unif = 0.5 * norm_PL + 2.0 * math.log(X) + 4.0
        # log(E_tot_unif) ~ log(2 * (T_quad / h_t) * (A_L + 6) * 0.443 * beta^{1.5}) - 2 * beta_unif
        log_E_unif = (
            math.log(2.0 / h_t)
            + log_T_quad
            + math.log(A_L + 6.0)
            + math.log(0.443)
            + 1.5 * math.log(beta_unif)
            - 2.0 * beta_unif
        )
        Delta_unif = 2.0 * beta_unif / delta
        # Dyadic shells j from j0 = floor(log2(T0)) to j1 = ceil(log2(T_quad)):
        j0 = max(1, int(math.floor(math.log2(T0))))
        j1 = int(math.ceil(log_T_quad / math.log(2.0)))
        # On shell j, M_j = 2^j / h_t, choose beta_j = 0.5 * j * ln(2) + 0.5 * ln(A_L+6) + 1.5 * ln(j+2) + 3.0
        beta_j0 = 0.5 * j0 * math.log(2.0) + 0.5 * math.log(A_L + 6.0) + 1.5 * math.log(j0 + 2.0) + 3.0
        Delta_j0 = 2.0 * beta_j0 / delta
        # Shell sum: each term <= (2/h_t) * 0.443 * beta_j^{1.5} * e^{-6} / (j+2)^3 -> sum <= C / j0^2
        # Compute upper estimate directly by summing over j0..min(j1, j0+200) + tail
        E_dyadic = 0.0
        for j in range(j0, min(j1, j0 + 300) + 1):
            bj = 0.5 * j * math.log(2.0) + 0.5 * math.log(A_L + 6.0) + 1.5 * math.log(j + 2.0) + 3.0
            log_ej = math.log(2.0 / h_t) + j * math.log(2.0) + math.log(A_L + 6.0) + math.log(0.443) + 1.5 * math.log(bj) - 2.0 * bj
            E_dyadic += math.exp(log_ej)
        rows.append(
            {
                "X": X,
                "2L": round(2 * L, 3),
                "norm_PL": round(norm_PL, 3),
                "log_T_quad": round(log_T_quad, 2),
                "T0_8X": T0,
                "beta_unif": round(beta_unif, 2),
                "Delta_unif_over_T0": float(f"{Delta_unif / T0:.3e}"),
                "E_tot_unif_est": float(f"{math.exp(log_E_unif):.3e}"),
                "beta_dyadic_at_T0": round(beta_j0, 2),
                "Delta_dyadic_over_T0": float(f"{Delta_j0 / T0:.3e}"),
                "E_tot_dyadic_est": float(f"{E_dyadic:.3e}"),
            }
        )
    return rows


def test_X32_tight_frame():
    X = 32
    L = 0.5 * math.log(X)
    delta = 0.8
    beta = 24.0
    h_t = 2.0 * math.pi / delta
    c0, chi_max, c0_delta = kaiser_norm_c0(delta, beta, h_t)
    Delta_int = 61.0
    eps_stop = c0_delta / 4.4
    N = 225  # L*Delta_int = 1.733 * 61 = 105.7 -> N=225 gives super-exponential tail

    # Cover [240, 380] with padded centers m in [27..52] (t in [212.1, 408.4])
    m1, m2 = 27, 52
    centers = [m * h_t for m in range(m1, m2 + 1)]
    t_chk = np.linspace(240.0, 380.0, 1401)
    W_chk = np.zeros_like(t_chk)
    for tm in centers:
        v1 = c0 * kaiser_hat_unnorm(t_chk - tm, delta, beta)
        v2 = c0 * kaiser_hat_unnorm(t_chk + tm, delta, beta)
        W_chk += v1 * v1 + v2 * v2
    eps_flat = float(np.max(1.0 - W_chk))

    n_pan = 16
    gx, gw = leggauss(36)
    edges = np.linspace(-Delta_int, Delta_int, n_pan + 1)
    s = np.concatenate([0.5 * (b - a) * gx + 0.5 * (a + b) for a, b in zip(edges[:-1], edges[1:])])
    ws = np.concatenate([0.5 * (b - a) * gw for a, b in zip(edges[:-1], edges[1:])])
    chi_sq = (c0 * kaiser_hat_unnorm(s, delta, beta)) ** 2
    K = len(s)
    ks = np.arange(N)
    J = np.empty((N, K), dtype=np.float64)
    Ls = L * s
    for k in range(N):
        J[k] = spherical_jn(k, Ls)
    V = np.sqrt(2.0 * L * (2.0 * ks + 1.0))[:, None] * J  # pure real basis i^k e_k!
    wG = (ws * chi_sq) / (2.0 * math.pi)
    G_mat = (V * wG[None, :]) @ V.T
    G_mat = 0.5 * (G_mat + G_mat.T)

    cmb = prime_comb(X)
    A_L = sum(2.0 * w for _, w, _ in cmb)
    eta_stop = (5.38 + A_L + 1.0) * (eps_stop ** 2)

    bands = []
    for m, tm in zip(range(m1, m2 + 1), centers):
        t = tm + s
        P_val = np.zeros(K)
        for _, w, lg in cmb:
            P_val += 2.0 * w * np.cos(t * lg)
        Om_val = np.real(digamma(0.25 + 0.5j * t)) - math.log(math.pi)
        wW = (ws * chi_sq * (Om_val - P_val)) / (2.0 * math.pi)
        W_mat = (V * wW[None, :]) @ V.T
        W_mat = 0.5 * (W_mat + W_mat.T)
        lo_b, hi_b = -1.0, 2.0
        for _ in range(28):
            mid = 0.5 * (lo_b + hi_b)
            if float(eigh(W_mat - mid * G_mat, eigvals_only=True)[0]) >= -1e-13:
                lo_b = mid
            else:
                hi_b = mid
        bands.append({"m": m, "t_m": round(tm, 2), "beta_m": round(lo_b, 4)})
    min_b = min(b["beta_m"] for b in bands)
    worst = min(bands, key=lambda b: b["beta_m"])
    om_240 = float(np.real(digamma(0.25 + 0.5j * 240.0)) - math.log(math.pi))
    beta_eff = min_b * (1.0 - eps_flat) - eps_flat * (A_L - om_240)
    E_tot = 2.0 * len(bands) * eta_stop
    return {
        "X": X,
        "2L": round(2 * L, 4),
        "A_L": round(A_L, 4),
        "T_quad": 2076.3,
        "Zhu_T1": "3.64e8",
        "covered_interval": [240, 380],
        "M_bands": len(bands),
        "m_range": [m1, m2],
        "t_range": [round(centers[0], 2), round(centers[-1], 2)],
        "eps_flat_on_240_380": float(f"{eps_flat:.3e}"),
        "min_beta_m": min_b,
        "worst_band": worst,
        "residual_symbol_lb_beta_eff": round(beta_eff, 4),
        "E_tot_est": float(f"{E_tot:.3e}"),
        "bands": bands,
    }


if __name__ == "__main__":
    scaling = compute_global_error_scaling()
    print("=== Global E_tot(X) scaling across ENTIRE [T_0(X), T_quad(X)] ===")
    for r in scaling:
        print(
            f"  X={r['X']:7d} | log(T_quad)={r['log_T_quad']:7.2f} | "
            f"unif beta={r['beta_unif']:6.2f}, D/T0={r['Delta_unif_over_T0']:.2e}, E_tot={r['E_tot_unif_est']:.2e} | "
            f"dyadic beta(T0)={r['beta_dyadic_at_T0']:5.2f}, D/T0={r['Delta_dyadic_over_T0']:.2e}, E_tot={r['E_tot_dyadic_est']:.2e}"
        )
    x32 = test_X32_tight_frame()
    print(
        f"\n=== X=32 tight-frame probe on [240, 380] (T_quad=2076.3, Zhu T_1=3.64e8) ===\n"
        f"  M={x32['M_bands']} bands {x32['t_range']}, eps_flat={x32['eps_flat_on_240_380']:.2e}, "
        f"min_beta={x32['min_beta_m']:+.4f} (at t={x32['worst_band']['t_m']}), "
        f"beta_eff={x32['residual_symbol_lb_beta_eff']:+.4f}, E_tot_est={x32['E_tot_est']:.2e}"
    )
    Path("data/gabor_global_scaling.json").write_text(
        json.dumps({"global_E_tot_scaling": scaling, "X32_probe_240_380": x32}, indent=2),
        encoding="utf-8",
    )
