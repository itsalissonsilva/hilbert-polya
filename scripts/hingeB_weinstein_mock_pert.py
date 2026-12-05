"""Check how a single mock off-line zero pair (sigma=0.15, gamma1=14.1347) breaks the
exact Weinstein-Aronszajn rank-1 invariants of H_X^{even} and H_X^{odd} on X = 8, 16, 32, 64."""

from __future__ import annotations

import json
import math
from pathlib import Path

import numpy as np
from numpy.polynomial.legendre import leggauss, legvander
from scipy.linalg import eigh
from scipy.special import iv as bessel_iv

from hingeB_arch_tail_and_barrier import build_Q_lo_arch


def main():
    sigma, gamma1 = 0.15, 14.13472514
    rows = []
    for X, m1, N in [(8, 5, 90), (16, 10, 120), (32, 16, 150), (64, 24, 180)]:
        L = 0.5 * math.log(X)
        gx, gw = leggauss(128)
        u = 0.5 * L * (gx + 1.0)
        wu = 0.5 * L * gw
        P_all = legvander(u / L, 2 * N)
        rec = {"X": X, "2L": round(2 * L, 4)}
        for par in ("even", "odd"):
            mats = build_Q_lo_arch(X, 0.5, 14.0, m1, N, par)
            H = 0.5 * (mats["M_tot"] - mats["M_pole"] + (mats["M_tot"] - mats["M_pole"]).T)
            modes = np.array([2 * k + (0 if par == "even" else 1) for k in range(N)])
            B_u = np.array([math.sqrt((2 * int(n) + 1) / (2.0 * L)) * P_all[:, int(n)] for n in modes])
            if par == "even":
                va = 2.0 * (B_u @ (wu * np.cos(gamma1 * u) * np.cosh(sigma * u)))
                vb = 2.0 * (B_u @ (wu * np.sin(gamma1 * u) * np.sinh(sigma * u)))
                vc = 2.0 * (B_u @ (wu * np.cos(gamma1 * u)))
                dQ = 2.0 * (np.outer(va, va) - np.outer(vb, vb) - np.outer(vc, vc))
            else:
                va = 2.0 * (B_u @ (wu * np.cos(gamma1 * u) * np.sinh(sigma * u)))
                vb = 2.0 * (B_u @ (wu * np.sin(gamma1 * u) * np.cosh(sigma * u)))
                vc = 2.0 * (B_u @ (wu * np.sin(gamma1 * u)))
                dQ = 2.0 * (np.outer(vb, vb) - np.outer(va, va) - np.outer(vc, vc))
            Hp = 0.5 * (H + dQ + (H + dQ).T)
            evH, VH = eigh(Hp)
            evQ = eigh(mats["M_tot"] + dQ, eigvals_only=True)
            morse = int(np.sum(evH < -1e-6))
            h_min3 = [round(float(x), 4) for x in evH[:3]]
            q_min2 = [round(float(x), 4) for x in evQ[:2]]
            rec[par] = {"morse_H_pert": morse, "H_min3": h_min3, "Q_min2": q_min2}
            was = 1 if par == "even" else 0
            print(f"X={X:2d} {par.upper():4s} pert: Morse(H)={morse} (was {was}) | H_eigs={h_min3} | Q_min={q_min2}", flush=True)
        rows.append(rec)
    Path("data/hingeB_weinstein_mock_pert.json").write_text(json.dumps(rows, indent=2), encoding="utf-8")


if __name__ == "__main__":
    main()
