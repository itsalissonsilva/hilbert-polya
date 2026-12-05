"""Exact verification of the bandwidth-localized modulated prime-form norm:
  mu(t_0; Delta) := sup { <P_L f, f> / ||f||_2^2 : supp(f) subset [-L, L], f in V_Delta(t_0) }
where V_Delta(t_0) = { e^{i t_0 u} phi(u) : phi in span{T_0, ..., T_{M-1}} (Legendre deg < M on [-L, L]) }
so phi has effective frequency bandwidth Delta ~ M / (e L / 2) around t_0!

Crucial distinction (avoiding any finite-grid artifact):
- On ALL of L^2(-L, L) (M -> inf), M_{t_0}^* P_L M_{t_0} is unitarily equivalent to P_L, so
  lim_{Delta -> inf} mu(t_0; Delta) = ||P_L||_{L^2(-L, L)} for EVERY t_0 (since phi can oscillate at -t_0!).
- For a FIXED frequency-localization bandwidth Delta << t_0 (e.g., packets localized inside [t_0 - Delta, t_0 + Delta]),
  mu(t_0; Delta) measures the TRUE local quadratic-form strength of P_L in the band [t_0 - Delta, t_0 + Delta]!
  It is strictly smaller than BOTH the global norm ||P_L|| AND the pointwise peak max_{|s|<=Delta} P_L(t_0 + s)!
"""

from __future__ import annotations

import json
import math
from pathlib import Path

import numpy as np
from numpy.polynomial.legendre import leggauss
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
    return [(n, mangoldt_float(n) / math.sqrt(n), math.log(n)) for n in range(2, X) if mangoldt_float(n) > 0]


def local_modulated_norm_vs_bandwidth(X: int, t0_list: list[float], M_list: list[int]):
    """Compute exact <P_L^{(t_0)} phi, phi> / ||phi||^2 maximized over Legendre polynomials phi of degree < M
    on [-L, L], using exact piecewise Gauss-Legendre integration over every overlap interval [-L, L - log n].
    """
    L = 0.5 * math.log(X)
    cmb = prime_comb(X)
    A_L = 2.0 * sum(w for _, w, _ in cmb)
    M_max = max(M_list)

    # Precompute EXACT real overlap matrices S_n (M_max x M_max) where
    # (S_n)_{a, b} = int_{-L}^{L - log n} T_a(u + log n) T_b(u) du
    # (exact 64-pt GL on [-L, L - log n] since T_a(u+lg) T_b(u) is a polynomial of degree <= 2*M_max - 2!)
    n_gl = max(64, M_max + 4)
    gx, gw = leggauss(n_gl)

    def eval_T(u_arr: np.ndarray, M_deg: int) -> np.ndarray:
        s = u_arr / L
        out = np.empty((len(s), M_deg))
        P0 = np.ones_like(s)
        out[:, 0] = P0 * math.sqrt(0.5 / L)
        if M_deg > 1:
            P1 = s.copy()
            out[:, 1] = P1 * math.sqrt(1.5 / L)
            for k in range(2, M_deg):
                Pk = ((2 * k - 1) * s * P1 - (k - 1) * P0) / k
                out[:, k] = Pk * math.sqrt((k + 0.5) / L)
                P0, P1 = P1, Pk
        return out

    S_mats = []
    lgs = []
    ws = []
    for _, w, lg in cmb:
        a, b = -L, L - lg
        u = 0.5 * (b - a) * gx + 0.5 * (a + b)
        wu = 0.5 * (b - a) * gw
        Ta = eval_T(u + lg, M_max)
        Tb = eval_T(u, M_max)
        Sn = (Ta * wu[:, None]).T @ Tb  # (M_max, M_max)
        S_mats.append(Sn)
        lgs.append(lg)
        ws.append(w)

    # At t0: P_L^{(t0)} = sum w_n (e^{-i t0 lg} S_n + e^{+i t0 lg} S_n^T)  (Hermitian!)
    out = []
    for t0 in t0_list:
        om = float(np.real(digamma(0.25 + 0.5j * t0)) - math.log(math.pi))
        P_pt = sum(2.0 * w * math.cos(t0 * lg) for w, lg in zip(ws, lgs))
        H_full = np.zeros((M_max, M_max), dtype=np.complex128)
        for w, lg, Sn in zip(ws, lgs, S_mats):
            ph = np.exp(-1j * t0 * lg)
            H_full += w * (ph * Sn + np.conj(ph) * Sn.T)
        row = {"t0": t0, "Omega(t0)": round(om, 4), "P_L_pointwise(t0)": round(P_pt, 4), "by_M": {}}
        for M in M_list:
            ev = eigh(H_full[:M, :M], eigvals_only=True)
            # Effective bandwidth of degree < M Legendre modes on [-L, L] is Delta ~ M / L
            row["by_M"][f"M={M} (Delta~{M/L:.0f})"] = round(float(ev[-1]), 4)
        out.append(row)
        b_str = ", ".join(f"{k}: {v:.3f}" for k, v in row["by_M"].items())
        print(f"  X={X:2d} t0={t0:7.2f} | Om={om:5.3f}, P_pt={P_pt:+6.3f} | mu(t0; M): {b_str}", flush=True)
    return out


if __name__ == "__main__":
    res = {}
    print("=== Bandwidth-dependent local modulated prime norm mu(t0; M) at pointwise peaks ===")
    # X = 8 (||P_L|| = 2.057, T_quad = 49.2): test t0 = 0, 15.48, 45.32, 281.03, 1550.15
    res["X=8"] = local_modulated_norm_vs_bandwidth(8, [0.0, 45.32, 281.03, 1550.15], [6, 15, 30, 60])
    # X = 16 (||P_L|| = 3.638, T_quad = 239): test t0 = 0, 108.78, 281.03, 1178.65
    res["X=16"] = local_modulated_norm_vs_bandwidth(16, [0.0, 108.78, 281.03, 1178.65], [6, 15, 30, 60])
    # X = 32 (||P_L|| = 5.805, T_quad = 2090): test t0 = 0, 281.03, 1550.15 (a huge pointwise peak!)
    res["X=32"] = local_modulated_norm_vs_bandwidth(32, [0.0, 281.03, 1550.15], [6, 15, 30, 60])
    Path("data/sandwiched_band_norm.json").write_text(json.dumps(res, indent=2), encoding="utf-8")
