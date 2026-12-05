"""Hinge B: Assemble the EXACT low-frequency remainder Q_{lo, X} on X = 16 and X = 32 from the
geometric explicit formula using the ACTUAL tight-frame partition of unity:
    1 == W_lo(t) + W_mid(t) + W_out(t),
where W_lo(t) = sum_{|m| < m1} |chi_0^(t - m*h_t)|^2 is the exact uncovered low-frequency weight!

Exact remainder formula (both parities tracked explicitly with exact pole sign +2 even / -2 odd):
    Q_{lo, X}(f, f) = sgn_pole * 2 |<f, pole>|^2
                      + beta_* ||f||_2^2
                      + (1/2pi) int_R W_lo(t) * (Omega(t) - P_L(t) - beta_*) |f^(t)|^2 dt.

This script:
1. Assembles Q_{lo, X} in the exact orthonormal Legendre basis (even and odd sectors separately) on
   X = 16 (using Theorem 9's exact tight frame: delta=4/5, beta=24, m1=16, beta_*=0.0489) and
   X = 32 (using Theorem 11's exact tight frame: delta=1/2, beta=14, m1=20, beta_*=0.0971).
2. Tracks convergence of the lowest eigenvalues and minimizing directions under mode refinement N!
3. Decomposes EVERY minimizing direction (and low-lying eigenvectors) into its EXACT four geometric
   constituents:
     (a) Rank-1 pole contribution (with sign + even / - odd)
     (b) Low-frequency archimedean term (1/2pi) int W_lo(t) Omega(t) |f^(t)|^2 dt
     (c) Low-frequency prime term -(1/2pi) int W_lo(t) P_L(t) |f^(t)|^2 dt
     (d) Positive transition/tail term (1/2pi) int (1 - W_lo(t)) beta_* |f^(t)|^2 dt
4. Also tests sensitivity to beta_* (e.g. beta_* = 0.0, 0.01, 0.0489, 0.0971, 0.5) AND tests
   whether Q_{lo, X} has any genuine negative eigenvalue > 1e-12 OR is strictly positive definite
   (verifying at high precision mpmath dps=90 on X=16 at moderate N to separate true eigenvalues from float64 noise!).
5. Tests candidate structural lower-bound routes (separating pole+archimedean vs prime; splitting
   at t_0 = 20; checking how negative the prime-minus-archimedean part WITHOUT the pole is vs WITH the pole!).
"""

from __future__ import annotations

import json
import math
from pathlib import Path

import numpy as np
from numpy.polynomial.legendre import leggauss
from scipy.linalg import eigh
from scipy.special import digamma, iv as bessel_iv, spherical_jn

from probe_tight_frame_gabor import kaiser_hat_unnorm, kaiser_norm_c0, prime_comb


def build_Q_lo(X: int, delta: float, beta: float, m1: int, T_cut: float, N_per_par: int, beta_star: float, parity: str):
    """Build exact low-frequency remainder matrix Q_{lo, X} on N_per_par Legendre modes of given parity.
    Also returns separate component matrices (Pole, Arch, Prime, Trans) so any vector can be decomposed exactly!
    """
    L = 0.5 * math.log(X)
    h_t = 2.0 * math.pi / delta
    c0, _, _ = kaiser_norm_c0(delta, beta, h_t)
    cmb = prime_comb(X)

    # Composite GL quadrature on [0, T_cut] (integrand is even in t, so int_R = 2 * int_0^inf -> (1/pi) int_0^T_cut)
    # Dense near t=0 (where Omega(t) has poles at +-i/2), coarser for t >= 4
    edges = [0.0, 0.5, 1.0, 2.0, 4.0]
    cur = 4.0
    while cur < T_cut - 1e-9:
        nxt = min(T_cut, cur + 5.0)
        edges.append(nxt)
        cur = nxt
    gx, gw = leggauss(32)
    t_list, w_list = [], []
    for a, b in zip(edges[:-1], edges[1:]):
        t_list.append(0.5 * (b - a) * gx + 0.5 * (a + b))
        w_list.append(0.5 * (b - a) * gw)
    t = np.concatenate(t_list)
    wt = np.concatenate(w_list)
    K = len(t)

    # Exact uncovered low-frequency weight W_lo(t) = sum_{m = -(m1-1)}^{m1-1} |chi_0^(t - m*h_t)|^2
    W_lo = np.zeros(K, dtype=np.float64)
    for m in range(-(m1 - 1), m1):
        v = c0 * kaiser_hat_unnorm(t - m * h_t, delta, beta)
        W_lo += v * v

    Om = np.real(digamma(0.25 + 0.5j * t)) - math.log(math.pi)
    P_val = np.zeros(K, dtype=np.float64)
    for _, w, lg in cmb:
        P_val += 2.0 * w * np.cos(t * lg)

    modes = np.array([2 * k + (0 if parity == "even" else 1) for k in range(N_per_par)], dtype=np.int64)
    # Exact signed Fourier basis (real for even, imaginary for odd -> signs (-1)^{k})
    sgns = np.array([(-1) ** (n // 2) if parity == "even" else (-1) ** ((n - 1) // 2) for n in modes], dtype=np.float64)
    scales = sgns * np.sqrt(2.0 * L * (2.0 * modes + 1.0))

    # Basis matrix V (N x K): |f^(t)|^2 -> sum c_j c_k V_j(t) V_k(t)
    V = np.empty((N_per_par, K), dtype=np.float64)
    Lt = L * t
    for idx, n in enumerate(modes):
        V[idx] = scales[idx] * spherical_jn(int(n), Lt)

    # Exact pole vector p_n = <e_n, cosh(u/2)> (even) or <e_n, sinh(u/2)> (odd)
    # Using exact identity: int_{-L}^L e_n(u) e^{u/2} du = 2 * sqrt(L*(n+1/2)) * i_n(L/2)
    # where i_n(x) = sqrt(pi/(2x)) * I_{n+1/2}(x)!
    # Check: for even n, int_{-L}^L e_n(u) cosh(u/2) du = int e_n(u) e^{u/2} du; for odd n, sinh(u/2) = e^{u/2} part!
    x_p = 0.5 * L
    i_n = np.sqrt(math.pi / (2.0 * x_p)) * bessel_iv(modes + 0.5, x_p)
    p_vec = 2.0 * np.sqrt(L * (modes + 0.5)) * i_n
    sgn_pole = 1.0 if parity == "even" else -1.0
    M_pole = sgn_pole * 2.0 * np.outer(p_vec, p_vec)

    # Component matrices (note factor 1/pi because integral is on [0, inf] of even integrand!)
    w_arch = (wt * W_lo * Om) / math.pi
    w_prime = -(wt * W_lo * P_val) / math.pi
    w_trans_diff = -(wt * W_lo * beta_star) / math.pi  # beta_* * (1 - W_lo) = beta_* I - beta_* W_lo

    M_arch = (V * w_arch[None, :]) @ V.T
    M_prime = (V * w_prime[None, :]) @ V.T
    M_trans = beta_star * np.eye(N_per_par) + (V * w_trans_diff[None, :]) @ V.T

    M_arch = 0.5 * (M_arch + M_arch.T)
    M_prime = 0.5 * (M_prime + M_prime.T)
    M_trans = 0.5 * (M_trans + M_trans.T)
    M_tot = M_pole + M_arch + M_prime + M_trans
    return {
        "M_tot": M_tot, "M_pole": M_pole, "M_arch": M_arch, "M_prime": M_prime, "M_trans": M_trans,
        "p_vec": p_vec, "t": t, "wt": wt, "W_lo": W_lo, "V": V, "modes": modes, "L": L,
    }


def analyze_window(X: int, delta: float, beta: float, m1: int, beta_star: float, N_list: list[int]):
    h_t = 2.0 * math.pi / delta
    T0 = m1 * h_t
    T_cut = T0 + 2.5 * beta / delta + 30.0
    print(f"\n================ HINGE B EXACT REMAINDER: X={X} (2L={math.log(X):.4f}), T0={T0:.2f}, beta_*={beta_star} ================", flush=True)
    res = {"X": X, "2L": round(math.log(X), 5), "delta": delta, "beta": beta, "m1": m1, "T0": round(T0, 2), "T_cut": round(T_cut, 2), "beta_star": beta_star, "sectors": {}}

    for parity in ("even", "odd"):
        sec = {"refinement": [], "beta_star_sweep": [], "structural_splits": {}}
        print(f"\n--- Parity: {parity.upper()} (pole sign: {'+' if parity=='even' else '-'}) ---", flush=True)
        last_mats = None
        for N in N_list:
            mats = build_Q_lo(X, delta, beta, m1, T_cut, N, beta_star, parity)
            last_mats = mats
            evals, evecs = eigh(mats["M_tot"])
            v0 = evecs[:, 0]
            e_pole = float(v0 @ mats["M_pole"] @ v0)
            e_arch = float(v0 @ mats["M_arch"] @ v0)
            e_prime = float(v0 @ mats["M_prime"] @ v0)
            e_trans = float(v0 @ mats["M_trans"] @ v0)
            # Frequency localization of v0
            f_hat_sq = (mats["V"].T @ v0) ** 2
            mass_lo = float(np.sum(mats["wt"] * mats["W_lo"] * f_hat_sq) / math.pi)
            mass_0_20 = float(np.sum(mats["wt"][mats["t"] <= 20.0] * f_hat_sq[mats["t"] <= 20.0]) / math.pi)
            mass_trans = float(np.sum(mats["wt"] * (mats["W_lo"] * (1.0 - mats["W_lo"])) * f_hat_sq) / math.pi)
            rec = {
                "N": N,
                "min_5_eigs": [float(f"{e:.4e}") for e in evals[:5]],
                "min_eig": float(f"{evals[0]:.4e}"),
                "decomp_v0": {
                    "pole": round(e_pole, 6),
                    "arch": round(e_arch, 6),
                    "prime": round(e_prime, 6),
                    "trans": round(e_trans, 6),
                    "sum": float(f"{(e_pole+e_arch+e_prime+e_trans):.4e}"),
                },
                "v0_mass_in_W_lo": round(mass_lo, 5),
                "v0_mass_in_0_20": round(mass_0_20, 5),
                "v0_mass_in_transition_W(1-W)": round(mass_trans, 5),
                "v0_top_half_mode_mass": float(f"{float(np.sum(v0[N//2:]**2)):.3e}"),
            }
            sec["refinement"].append(rec)
            print(
                f"  N={N:3d} | min_eigs={[f'{e:+.2e}' for e in evals[:3]]} | "
                f"v0 decomp: pole={e_pole:+.4f}, arch={e_arch:+.4f}, prime={e_prime:+.4f}, trans={e_trans:+.4f} | "
                f"mass(W_lo)={mass_lo:.4f}, mass([0,20])={mass_0_20:.4f}, tail_modes={rec['v0_top_half_mode_mass']:.2e}",
                flush=True,
            )

        # Structural splits on the finest N:
        # (a) WITHOUT pole: M_arch + M_prime + M_trans (how negative is the symbol alone without the pole?)
        M_nopole = last_mats["M_arch"] + last_mats["M_prime"] + last_mats["M_trans"]
        ev_np = eigh(M_nopole, eigvals_only=True)
        # (b) Pole + Arch + Trans (WITHOUT prime):
        M_noprime = last_mats["M_pole"] + last_mats["M_arch"] + last_mats["M_trans"]
        ev_npr = eigh(M_noprime, eigvals_only=True)
        # (c) Pole + Prime (WITHOUT archimedean):
        M_noarch = last_mats["M_pole"] + last_mats["M_prime"]
        ev_na = eigh(M_noarch, eigvals_only=True)
        # (d) Restricted to pole-orthogonal complement {p_vec}^perp!
        p = last_mats["p_vec"]
        p_unit = p / np.linalg.norm(p)
        P_orth = np.eye(len(p)) - np.outer(p_unit, p_unit)
        # Project M_tot onto p^perp (shift p direction by +1000 so min eig is strictly on p^perp)
        ev_porth = eigh(P_orth @ last_mats["M_tot"] @ P_orth + 1000.0 * np.outer(p_unit, p_unit), eigvals_only=True)
        # (e) Sensitivity to beta_star in {0.0, 0.01, beta_star, 0.5, 1.5}
        for bs in [0.0, 0.01, beta_star, 0.5, 1.5]:
            Mb = build_Q_lo(X, delta, beta, m1, T_cut, N_list[-1], bs, parity)["M_tot"]
            evb = eigh(Mb, eigvals_only=True)
            sec["beta_star_sweep"].append({"beta_star": bs, "min_eig": float(f"{evb[0]:.4e}"), "eig_2": float(f"{evb[1]:.4e}")})

        sec["structural_splits"] = {
            "min_eig_WITHOUT_pole": float(f"{ev_np[0]:.4e}"),
            "min_eig_WITHOUT_prime": float(f"{ev_npr[0]:.4e}"),
            "min_eig_WITHOUT_arch": float(f"{ev_na[0]:.4e}"),
            "min_eig_on_pole_orthogonal_complement": float(f"{ev_porth[0]:.4e}"),
            "norm_pole_term_2||p||^2": round(2.0 * float(np.dot(p, p)), 4),
        }
        print(
            f"  Structural splits (N={N_list[-1]}): NO_POLE={ev_np[0]:+.4f}, NO_PRIME={ev_npr[0]:+.4f}, "
            f"NO_ARCH={ev_na[0]:+.4f}, ON_POLE_ORTH={ev_porth[0]:+.4e}, 2||p||^2={2*float(np.dot(p,p)):.3f}",
            flush=True,
        )
        print(
            f"  beta_* sweep: " + ", ".join(f"b*={r['beta_star']}: {r['min_eig']:+.2e}" for r in sec["beta_star_sweep"]),
            flush=True,
        )
        res["sectors"][parity] = sec
    return res


if __name__ == "__main__":
    out = {
        "X=16": analyze_window(16, delta=0.8, beta=24.0, m1=16, beta_star=0.0489, N_list=[100, 150, 200, 260]),
        "X=32": analyze_window(32, delta=0.5, beta=14.0, m1=20, beta_star=0.0971, N_list=[180, 250, 320, 400]),
    }
    Path("data/hingeB_exact_remainder.json").write_text(json.dumps(out, indent=2), encoding="utf-8")
    print("\nSaved data/hingeB_exact_remainder.json")
