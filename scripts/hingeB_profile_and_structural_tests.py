"""Hinge B deep structural diagnosis:
1. Exact frequency profile of the minimizing directions v0 of Q_{lo, X} on X = 16 and X = 32
   (both even and odd parities): where in [0, T_cut] does the negative energy live?
2. Test keeping the ACTUAL per-band certified margins beta_m (from certified_gabor_band_X16.json and
   certified_gabor_band_X32.json) + outer tail beta_out = 1.0 instead of flattening everything to
   min_m beta_m: does the artificial negative eigenvalue (-1.19e-2 at X=16, -6.08e-5 at X=32) vanish?
3. Test Candidate B3 (splitting [0, T0] at t_split = 20 into core [0, 20] + [20, T0]) to see whether
   core+pole and [20, T0] decouple or strongly couple!
4. Track scaling of min_eig(Q_{lo, X}) along the exhaustion X = 8 -> 16 -> 32 -> 64 at T0 ~ 8X
   for both flat beta_* = 0.05 and beta_* = 0.5 (and check exact Q_lo when W_lo is a hard cutoff vs
   smooth tight-frame weight!).
"""

from __future__ import annotations

import json
import math
from pathlib import Path

import numpy as np
from numpy.polynomial.legendre import leggauss
from scipy.linalg import eigh
from scipy.special import digamma, iv as bessel_iv, spherical_jn

from hingeB_exact_remainder_study import build_Q_lo
from probe_tight_frame_gabor import kaiser_hat_unnorm, kaiser_norm_c0, prime_comb


def profile_minimizer(X: int, delta: float, beta: float, m1: int, beta_star: float, N: int, cert_json: str | None = None):
    L = 0.5 * math.log(X)
    h_t = 2.0 * math.pi / delta
    T0 = m1 * h_t
    T_cut = T0 + 2.5 * beta / delta + 30.0
    out = {}
    for parity in ("even", "odd"):
        mats = build_Q_lo(X, delta, beta, m1, T_cut, N, beta_star, parity)
        evals, evecs = eigh(mats["M_tot"])
        v0 = evecs[:, 0]
        t = mats["t"]
        wt = mats["wt"]
        W_lo = mats["W_lo"]
        f_sq = (mats["V"].T @ v0) ** 2
        # Frequency energy bins: [0, 20], [20, T0-30], [T0-30, T0+30] (transition!), [T0+30, T_cut]
        bins = [
            ("0_20", (t <= 20.0)),
            ("20_T0m30", (t > 20.0) & (t <= T0 - 30.0)),
            ("trans_T0pm30", (t > T0 - 30.0) & (t <= T0 + 30.0)),
            ("above_T0p30", (t > T0 + 30.0)),
        ]
        bin_mass = {}
        for name, mask in bins:
            bin_mass[name] = round(float(np.sum(wt[mask] * f_sq[mask]) / math.pi), 5)
        t_peak = float(t[int(np.argmax(f_sq))])

        # Check Candidate B3: split Q_lo at t_split = 20 into:
        #   Core_20 = pole + (1/pi) int_0^20 W_lo (Om - P_L) |f^|^2
        #   Mid_20_T0 = (1/pi) int_20^inf [W_lo (Om - P_L) + (1 - W_lo) beta_*] |f^|^2
        Om = np.real(digamma(0.25 + 0.5j * t)) - math.log(math.pi)
        cmb = prime_comb(X)
        P_val = sum(2.0 * w * np.cos(t * lg) for _, w, lg in cmb)
        mask20 = t <= 20.0
        w_core = np.where(mask20, wt * W_lo * (Om - P_val) / math.pi, 0.0)
        w_mid = np.where(~mask20, wt * W_lo * (Om - P_val - beta_star) / math.pi, -wt * W_lo * beta_star / math.pi)
        M_core = mats["M_pole"] + (mats["V"] * w_core[None, :]) @ mats["V"].T
        M_mid = beta_star * np.eye(N) + (mats["V"] * w_mid[None, :]) @ mats["V"].T
        M_core = 0.5 * (M_core + M_core.T)
        M_mid = 0.5 * (M_mid + M_mid.T)
        ev_core = float(eigh(M_core, eigvals_only=True)[0])
        ev_mid = float(eigh(M_mid, eigvals_only=True)[0])

        # Also test NON-FLATTENED remainder using actual certified per-band beta_m + outer beta_out = 1.0!
        nonflat_min_eig = None
        if cert_json is not None:
            cd = json.loads(Path(cert_json).read_text(encoding="utf-8"))
            c0, _, _ = kaiser_norm_c0(delta, beta, h_t)
            # Extend T_cut past last certified band m2!
            m2 = cd["band_index_range"][1]
            T_cut2 = m2 * h_t + 2.5 * beta / delta + 30.0
            edges2 = [0.0, 0.5, 1.0, 2.0, 4.0]
            cur = 4.0
            while cur < T_cut2 - 1e-9:
                nxt = min(T_cut2, cur + 5.0)
                edges2.append(nxt)
                cur = nxt
            gx, gw = leggauss(32)
            t2 = np.concatenate([0.5 * (b - a) * gx + 0.5 * (a + b) for a, b in zip(edges2[:-1], edges2[1:])])
            wt2 = np.concatenate([0.5 * (b - a) * gw for a, b in zip(edges2[:-1], edges2[1:])])
            W_lo2 = np.zeros_like(t2)
            for m in range(-(m1 - 1), m1):
                v = c0 * kaiser_hat_unnorm(t2 - m * h_t, delta, beta)
                W_lo2 += v * v
            W_mid_beta = np.zeros_like(t2)
            W_mid_sum = np.zeros_like(t2)
            for rec in cd["bands"]:
                mm = rec["m"]
                bm = rec["CERTIFIED_beta_m"]
                vp = c0 * kaiser_hat_unnorm(t2 - mm * h_t, delta, beta)
                vm = c0 * kaiser_hat_unnorm(t2 + mm * h_t, delta, beta)
                ww = vp * vp + vm * vm
                W_mid_sum += ww
                W_mid_beta += bm * ww
            W_out2 = np.maximum(0.0, 1.0 - W_lo2 - W_mid_sum)
            beta_out = 1.0
            Om2 = np.real(digamma(0.25 + 0.5j * t2)) - math.log(math.pi)
            P2 = sum(2.0 * w * np.cos(t2 * lg) for _, w, lg in cmb)
            # Integrand of Q_{lo, nonflat} = pole + beta_out*I + (1/pi) int [W_lo*(Om-P-beta_out) + (W_mid_beta - beta_out*W_mid_sum)] |f^|^2
            modes = mats["modes"]
            sgns = np.array([(-1) ** (n // 2) if parity == "even" else (-1) ** ((n - 1) // 2) for n in modes], dtype=np.float64)
            scales = sgns * np.sqrt(2.0 * L * (2.0 * modes + 1.0))
            V2 = np.array([scales[idx] * spherical_jn(int(n), L * t2) for idx, n in enumerate(modes)])
            w_nf = wt2 * (W_lo2 * (Om2 - P2 - beta_out) + (W_mid_beta - beta_out * W_mid_sum)) / math.pi
            M_nf = mats["M_pole"] + beta_out * np.eye(N) + (V2 * w_nf[None, :]) @ V2.T
            M_nf = 0.5 * (M_nf + M_nf.T)
            nonflat_min_eig = float(eigh(M_nf, eigvals_only=True)[0])

        out[parity] = {
            "flat_min_eig": float(f"{evals[0]:.4e}"),
            "nonflat_per_band_min_eig": float(f"{nonflat_min_eig:.4e}") if nonflat_min_eig is not None else None,
            "v0_freq_peak": round(t_peak, 2),
            "v0_bin_mass": bin_mass,
            "candB3_min_eig_core_0_20": round(ev_core, 4),
            "candB3_min_eig_mid_20_T0": round(ev_mid, 4),
        }
        print(
            f"  X={X:2d} {parity:4s} | flat={evals[0]:+.3e} -> nonflat(per-band beta_m)={nonflat_min_eig:+.3e} | "
            f"v0 peak t={t_peak:6.2f}, bins={bin_mass} | B3 core[0,20]={ev_core:+.3f}, mid[20,T0]={ev_mid:+.3f}",
            flush=True,
        )
    return out


def exhaustion_scaling_Qlo():
    """Track min_eig(Q_{lo, X}) along X = 8 -> 16 -> 32 -> 64 with unified tight frame (delta=0.5, beta=14)
    at T0 = 8*X (m1 = round(8*X / (4*pi))) for flat beta_* = 0.08 and beta_* = 0.50!"""
    delta = 0.5
    beta = 14.0
    h_t = 2.0 * math.pi / delta
    rows = []
    print("\n=== Exhaustion Scaling of min_eig(Q_{lo, X}) for X = 8, 16, 32, 64 (delta=0.5, beta=14, T0 ~ 8X) ===", flush=True)
    for X, N in [(8, 140), (16, 220), (32, 340), (64, 520)]:
        m1 = max(5, int(round(8.0 * X / h_t)))
        T0 = m1 * h_t
        T_cut = T0 + 2.5 * beta / delta + 30.0
        rec = {"X": X, "2L": round(math.log(X), 4), "m1": m1, "T0": round(T0, 2), "N": N}
        for bs in (0.08, 0.50):
            for par in ("even", "odd"):
                M = build_Q_lo(X, delta, beta, m1, T_cut, N, bs, par)["M_tot"]
                ev0 = float(eigh(M, eigvals_only=True)[0])
                rec[f"{par}_b{bs}"] = float(f"{ev0:.3e}")
        rows.append(rec)
        print(
            f"  X={X:2d} (T0={T0:6.1f}, N={N:3d}) | b*=0.08: even={rec['even_b0.08']:+.2e}, odd={rec['odd_b0.08']:+.2e} | "
            f"b*=0.50: even={rec['even_b0.5']:+.2e}, odd={rec['odd_b0.5']:+.2e}",
            flush=True,
        )
    return rows


if __name__ == "__main__":
    print("=== Profile & Non-Flattened Per-Band Remainder Test (X=16 and X=32) ===", flush=True)
    p16 = profile_minimizer(16, delta=0.8, beta=24.0, m1=16, beta_star=0.0489, N=240, cert_json="data/certified_gabor_band_X16.json")
    p32 = profile_minimizer(32, delta=0.5, beta=14.0, m1=20, beta_star=0.0971, N=340, cert_json="data/certified_gabor_band_X32.json")
    sc = exhaustion_scaling_Qlo()
    Path("data/hingeB_structural_analysis.json").write_text(
        json.dumps({"X16_profile": p16, "X32_profile": p32, "exhaustion_scaling": sc}, indent=2),
        encoding="utf-8",
    )
    print("\nSaved data/hingeB_structural_analysis.json")
