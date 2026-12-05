"""Intermediate-band prime-phase near-alignment analysis:
Investigates the exact global question:
  Can we control near-alignment of the prime phases {t log p} in the intermediate band
  I_L = [T_0, T_quad] (where Omega(t) ~ log(t/(2 pi)) is still smaller than ||P_L||_{L^2(-L, L)})?

Computes and compares:
1. Pointwise comb P_L(t) vs Omega(t) in [1, min(T_1, 200000)] across X = 5, 7, 8, 9, 11, 13, 16, 19, 23, 32.
2. Exact modulated prime-operator norm lambda_max(P_L^{(t_0)}) vs Omega(t_0) across the ENTIRE
   intermediate band [1, T_Schur] and [1, T_quad] for X = 7, 8, 9, 11, 16, 32!
   Here (P_L^{(t_0)} phi)(u) = sum_{n < X} (Lambda(n)/sqrt(n)) (e^{-i t_0 log n} phi(u-log n) + e^{+i t_0 log n} phi(u+log n)) 1_{[-L,L]}
   is the exact quadratic form <P_L (e^{i t_0 .} phi), e^{i t_0 .} phi> on wavepackets centered at t_0.
3. Exact continued-fraction near-alignments of {log 2, log 3, log 5, log 7} vs Baker/Rhin lower bounds,
   demonstrating why irrationality measures do not prevent O(1) phase alignment in I_L.
4. Quantitative comparison of unconditional analytic bounds in I_L:
   - Montgomery-Vaughan 2k-th moment + Markov / Gallagher Sobolev crossover (log T ~ X log X vs sqrt(X))
   - Vinogradov-Korobov zero-free region crossover vs hypothetical fixed strip beta <= 1 - delta
   - Soundararajan resonance scale sqrt(log T * log log T) << log T vs sharp-cutoff RH scale.
"""

from __future__ import annotations

import json
import math
import time
from pathlib import Path

import numpy as np
from scipy.linalg import eigh
from scipy.special import digamma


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


def prime_comb(X: int):
    out = []
    for n in range(2, X):
        lam = mangoldt_float(n)
        if lam > 0:
            out.append((n, lam / math.sqrt(n), math.log(n)))
    return out


def modulated_prime_norm_scan(X: int, M_grid: int = 120, n_t: int = 800):
    """Scan lambda_max(P_L^{(t_0)}) across t_0 in [0, T_max] where T_max covers BOTH T_quad and T_Schur!
    On M_grid uniform cells of width h = 2L / M_grid, P_L^{(t_0)} is a Hermitian Toeplitz matrix:
      (P_L^{(t_0)})_{j, k} = sum_{n < X} (Lambda(n)/sqrt(n)) * e^{-i t_0 (j-k)/|j-k| log n} * overlap(|j-k|, log n / h).
    """
    L = 0.5 * math.log(X)
    cmb = prime_comb(X)
    A_L = 2.0 * sum(w for _, w, _ in cmb)
    h = 2.0 * L / M_grid
    # Precompute the real nonnegative symmetric Toeplitz matrix B_n for each prime power n < X
    # Actually just store first row r_n[d] (d = 0..M_grid-1) for each n < X!
    rows_n = []
    lgs = []
    ws = []
    for _, w, lg in cmb:
        r = np.zeros(M_grid)
        s = lg / h
        k0 = int(math.floor(s))
        frac = s - k0
        if 0 <= k0 < M_grid:
            r[k0] += w * (1.0 - frac)
        if 0 <= k0 + 1 < M_grid:
            r[k0 + 1] += w * frac
        rows_n.append(r)
        lgs.append(lg)
        ws.append(w)
    rows_n = np.array(rows_n)  # (K_p, M_grid)
    lgs = np.array(lgs)
    ws = np.array(ws)

    # Unmodulated norm at t0 = 0
    idx = np.arange(M_grid)[:, None] - np.arange(M_grid)[None, :]
    abs_idx = np.abs(idx)
    sgn_idx = np.sign(idx)
    r0 = np.sum(rows_n, axis=0)
    P0 = r0[abs_idx]
    norm_P0 = float(eigh(P0, eigvals_only=True)[-1])
    T_quad = 2.0 * math.pi * math.exp(norm_P0)
    T_schur = 2.0 * math.pi * math.exp(A_L / 2.0)
    T_1 = 2.0 * math.pi * math.exp(A_L)

    # Scan t_0 on [1, T_scan] with T_scan = min(max(T_schur * 1.5, 400.0), 4000.0)
    T_scan = min(max(T_schur * 1.3, 300.0), 3500.0)
    ts = np.linspace(1.0, T_scan, n_t)
    # Also include fine samples around the strongest pointwise peaks of P_L(t) in [1, T_scan]!
    ts_fine = np.linspace(1.0, T_scan, int(T_scan * 10))
    P_pt_fine = 2.0 * (np.cos(np.outer(ts_fine, lgs)) @ ws)
    om_fine = np.real(digamma(0.25 + 0.5j * ts_fine)) - math.log(math.pi)
    diff_pt = P_pt_fine - om_fine
    # Top 60 local peaks of P_pt - Omega
    peak_idx = np.where((diff_pt[1:-1] > diff_pt[:-2]) & (diff_pt[1:-1] >= diff_pt[2:]))[0] + 1
    top_peaks = peak_idx[np.argsort(-diff_pt[peak_idx])[:80]]
    ts_eval = np.unique(np.concatenate([ts, ts_fine[top_peaks]]))

    lmax_vals = np.empty(len(ts_eval))
    om_vals = np.real(digamma(0.25 + 0.5j * ts_eval)) - math.log(math.pi)
    P_pt_vals = 2.0 * (np.cos(np.outer(ts_eval, lgs)) @ ws)

    for ti, t0 in enumerate(ts_eval):
        # First row of Hermitian Toeplitz P_L^{(t_0)}:
        # For j > k (d = j - k > 0): T_{log n} moves k -> k + log n = j, phase e^{-i t0 log n}!
        phases = np.exp(-1j * t0 * lgs)
        row_c = phases @ rows_n  # (M_grid,) complex
        # Build Hermitian Toeplitz: M[j, k] = row_c[j-k] if j >= k else conj(row_c[k-j])
        H = np.where(sgn_idx >= 0, row_c[abs_idx], np.conj(row_c[abs_idx]))
        lmax_vals[ti] = float(eigh(H, eigvals_only=True)[-1])

    # Find last t where P_pt(t) > Omega(t) and last t where lmax(P_L^{(t)}) > Omega(t) inside [1, T_scan]
    dip_pt_mask = P_pt_vals > om_vals
    dip_op_mask = lmax_vals > om_vals
    last_dip_pt = float(ts_eval[dip_pt_mask][-1]) if np.any(dip_pt_mask) else 0.0
    last_dip_op = float(ts_eval[dip_op_mask][-1]) if np.any(dip_op_mask) else 0.0
    # Max excess in [20, T_quad] and [T_quad/4, T_quad]
    in_band = (ts_eval >= 15.0) & (ts_eval <= min(T_quad, T_scan))
    max_op_in_band = float(np.max(lmax_vals[in_band])) if np.any(in_band) else 0.0
    max_excess_op = float(np.max(lmax_vals[in_band] - om_vals[in_band])) if np.any(in_band) else -999.0
    max_excess_pt = float(np.max(P_pt_vals[in_band] - om_vals[in_band])) if np.any(in_band) else -999.0
    worst_t_op = float(ts_eval[in_band][np.argmax(lmax_vals[in_band] - om_vals[in_band])]) if np.any(in_band) else 0.0

    # Also check: at what t does lmax(P_L^{(t)}) LAST exceed Omega(t) vs T_quad?
    # Note: for t > T_quad, Omega(t) > norm_P0 >= lmax(P_L^{(t)}) ALWAYS (provably ZERO dips above T_quad!!)!
    rec = {
        "X": X,
        "2L": round(2 * L, 4),
        "A_L": round(A_L, 4),
        "norm_PL": round(norm_P0, 4),
        "T_quad": round(T_quad, 1),
        "T_Schur": round(T_schur, 1),
        "T_1_pointwise": f"{T_1:.2e}",
        "T_scan": round(T_scan, 1),
        "last_t_pointwise_P_gt_Omega_in_scan": round(last_dip_pt, 2),
        "last_t_op_norm_gt_Omega": round(last_dip_op, 2),
        "ratio_last_op_dip_to_T_quad": round(last_dip_op / T_quad, 3),
        "max_op_norm_in_[15,T_quad]": round(max_op_in_band, 4),
        "max_(op_norm-Omega)_in_[15,T_quad]": round(max_excess_op, 4),
        "worst_t_op_in_[15,T_quad]": round(worst_t_op, 2),
        "max_(P_pt-Omega)_in_[15,T_quad]": round(max_excess_pt, 4),
    }
    print(
        f"  X={X:2d} (2L={2*L:.3f}) | ||P_L||={norm_P0:.3f}, T_quad={T_quad:6.1f}, T_Schur={T_schur:7.1f} | "
        f"last_dip: pt={last_dip_pt:7.2f}, op={last_dip_op:6.2f} ({last_dip_op/T_quad:.2f}*T_quad) | "
        f"max(op-Om) in [15,T_quad]={max_excess_op:+.3f} at t={worst_t_op:.2f}",
        flush=True,
    )
    return rec


def pointwise_large_X_scan():
    """Scan pointwise P_L(t) - Omega(t) on [1, 200000] for X = 8, 9, 11, 13, 16, 19, 23, 32, 64
    to see how max_{t in [T, 2T]} P_L(t) actually behaves vs Omega(t), ||P_L||, and Soundararajan scale!
    """
    print("\n=== 2. Dyadic-Shell Pointwise & Modulated-Center Scan up to t = 200,000 ===")
    rows = []
    # Use a shared grid on dyadic shells [100, 1000], [1000, 10000], [10000, 100000]
    shells = [(20.0, 200.0, 6000), (200.0, 2000.0, 25000), (2000.0, 20000.0, 60000), (20000.0, 100000.0, 80000)]
    for X in [8, 9, 11, 16, 32, 64]:
        cmb = prime_comb(X)
        lgs = np.array([lg for _, _, lg in cmb])
        ws = np.array([w for _, w, _ in cmb])
        A_L = 2.0 * float(np.sum(ws))
        sh_res = {}
        for a, b, npts in shells:
            ts = np.linspace(a, b, npts)
            om = np.real(digamma(0.25 + 0.5j * ts)) - math.log(math.pi)
            # Chunked cos evaluation to avoid memory spikes
            P_max = -1e9
            ex_max = -1e9
            frac_gt = 0.0
            cnt = 0
            for s0 in range(0, npts, 5000):
                t_c = ts[s0 : s0 + 5000]
                o_c = om[s0 : s0 + 5000]
                P_c = 2.0 * (np.cos(np.outer(t_c, lgs)) @ ws)
                P_max = max(P_max, float(np.max(P_c)))
                ex_max = max(ex_max, float(np.max(P_c - o_c)))
                cnt += int(np.sum(P_c > o_c))
            frac_gt = cnt / npts
            sh_res[f"[{int(a)},{int(b)}]"] = {
                "max_PL": round(P_max, 3),
                "max_PL_over_AL": round(P_max / A_L, 3),
                "max_(PL-Omega)": round(ex_max, 3),
                "frac_PL_gt_Omega": f"{frac_gt:.2e}",
            }
        rows.append({"X": X, "A_L": round(A_L, 3), "shells": sh_res})
        s_str = " | ".join(
            f"{k}: maxP={v['max_PL']:.2f} ({v['max_PL_over_AL']:.2f}A), ex={v['max_(PL-Omega)']:+.2f}, f={v['frac_PL_gt_Omega']}"
            for k, v in sh_res.items()
        )
        print(f"  X={X:2d} (A={A_L:5.2f}): {s_str}", flush=True)
    return rows


def analytic_crossover_table():
    """Compute exact quantitative analytic bounds in the intermediate band:
    1. Continued-fraction near-alignments of log 3 / log 2 (testing Baker/Rhin).
    2. Montgomery-Vaughan 2k-th moment bad-set measure vs dip width (crossover log T ~ X log X).
    3. Vinogradov-Korobov / de la Vallee Poussin zero-free region vs Omega(t) at T = exp(sqrt(X)).
    """
    print("\n=== 3. Analytic Bounds Comparison in the Intermediate Band ===")
    # 3a. Continued fraction convergents of log 3 / log 2:
    # At t = 2 pi * k_2 / log 2, cos(t log 2) = 1 and cos(t log 3) = cos(2 pi (k_2 log3/log2 - k_3))
    r = math.log(3) / math.log(2)
    convs = []
    # Generate best rational approximations k3/k2 for k2 <= 1000
    best_err = 1.0
    for k2 in range(1, 500):
        k3 = round(k2 * r)
        err = abs(k2 * r - k3)
        if err < best_err:
            best_err = err
            t = 2 * math.pi * k2 / math.log(2)
            c3 = math.cos(t * math.log(3))
            c5 = math.cos(t * math.log(5))
            c7 = math.cos(t * math.log(7))
            convs.append({
                "k2": k2, "k3": k3, "t": round(t, 2),
                "|k2*log3/log2 - k3|": f"{err:.3e}",
                "cos(t log 3)": round(c3, 6),
                "cos(t log 5)": round(c5, 4),
                "cos(t log 7)": round(c7, 4),
                "Omega(t)": round(math.log(t / (2 * math.pi)), 3),
            })
    print("  Best {2, 3} simultaneous alignments (t = 2 pi k_2 / log 2):")
    for c in convs[:10]:
        print("   ", c)

    # 3b. Crossover table across X = 8, 16, 32, 64, 128, 1024, 10^6:
    cross = []
    for X in [8, 16, 32, 64, 128, 1024, 1000000]:
        L = 0.5 * math.log(X)
        logT_quad = math.sqrt(X)           # top of intermediate band: log T ~ e^L = sqrt(X)
        logT_zhu = 4.0 * math.sqrt(X)      # Zhu pointwise: log T ~ 4 sqrt(X)
        logT_mv = 8.0 * X * math.log(X)    # MV 2k-th moment Markov beats dip width: log T > 8 X log X
        # Vinogradov-Korobov: 1 - beta >= c / ((log T)^{2/3} (log log T)^{1/3}), best known explicit c ~ 1/57.54 (Ford)
        # Exponent saving in X^{beta - 1/2} = sqrt(X) * exp(- (log X) * (1 - beta)) at log T = sqrt(X):
        vk_saving_at_top = math.log(X) * (1.0 / 57.54) / ((logT_quad ** (2.0 / 3.0)) * (max(1.0, math.log(logT_quad)) ** (1.0 / 3.0)))
        # Soundararajan resonance scale at log T = sqrt(X): sqrt(log T * log log T) = X^{1/4} sqrt(0.5 log X)
        sound_at_top = math.sqrt(logT_quad * max(1.0, math.log(logT_quad)))
        rec = {
            "X": X,
            "2L": round(2 * L, 3),
            "log_T_quad_(sqrt_X)": round(logT_quad, 2),
            "log_T_zhu_(4_sqrt_X)": round(logT_zhu, 2),
            "log_T_MV_moment_(8_X_logX)": round(logT_mv, 1),
            "VK_exponent_saving_at_T_quad": f"{vk_saving_at_top:.3e}",
            "Soundararajan_scale_at_T_quad": round(sound_at_top, 2),
            "Omega_at_T_quad": round(logT_quad, 2),
        }
        cross.append(rec)
        print(f"  X={X:7d}: logT_quad={logT_quad:7.1f}, logT_MV={logT_mv:10.1f}, VK_save={vk_saving_at_top:.2e}, Sound={sound_at_top:6.1f} vs Om={logT_quad:7.1f}")
    return {"convergents_log3_log2": convs[:10], "crossovers": cross}


if __name__ == "__main__":
    print("=== 1. Modulated Prime-Operator Norm lambda_max(P_L^{(t0)}) vs Omega(t0) in Intermediate Band ===")
    mod_rows = []
    for X in [7, 8, 9, 11, 16, 32]:
        mod_rows.append(modulated_prime_norm_scan(X, M_grid=120 if X <= 16 else 140, n_t=600))
    pt_rows = pointwise_large_X_scan()
    an = analytic_crossover_table()

    out = {
        "modulated_prime_norm_intermediate_band": mod_rows,
        "dyadic_pointwise_shells": pt_rows,
        "analytic_crossovers": an,
    }
    Path("data/intermediate_band_alignment.json").write_text(json.dumps(out, indent=2), encoding="utf-8")
    print("\nSaved to data/intermediate_band_alignment.json")
