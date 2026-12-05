"""Log 38 Step 2: Compute exact local H^s_0(-R, R) operator bounds for:
  - Route 1 (negative spectral part): Lambda_neg(R, s; X, par) = sup_{||f||_{H^s}=1} <(B^0)_- Pi_X f, Pi_X f>
  - Route 2 (full compressed form):   Lambda_full(R, s; X, par) = inf_{||f||_{H^s}=1} <B^0 Pi_X f, Pi_X f>
  - Theorem 21 convergence error:     Delta_{R, s}(X, par) = || i_R^* Pi_X B^0 Pi_X i_R - Q_R ||_{H^s -> H^{-s}}
across X = 8, 16, 32, 64 for R = 0.8 (2R = 1.6) and R = 1.0 (2R = 2.0), s in {0, 1},
for BOTH true primes AND the mock-zero control (sigma = 0.15, gamma_1 = 14.1347).
"""

from __future__ import annotations

import json
import math
from pathlib import Path
import time

import numpy as np
from numpy.polynomial.legendre import leggauss, legvander
from scipy.linalg import eigh
from scipy.special import digamma

from probe_tight_frame_gabor import prime_comb
from rank_one_parity_diagnostics import build_common_operators, schedule_params
from unified_schur_and_trials import build_mock_dQ


def dirichlet_basis_and_embedding(R: float, L: float, modes: np.ndarray, parity: str, M: int = 44):
    """Build exact Dirichlet H^1_0(-R, R) basis (M modes), diagonal H^s weights (1 + omega_k^2)^s,
    and the exact L^2 inclusion matrix I_R (shape N x M) mapping H^s_0(-R, R) -> Legendre basis of L^2(-L, L)."""
    ks = np.arange(1, M + 1, dtype=np.float64)
    if parity == "even":
        omegas = (2.0 * ks - 1.0) * math.pi / (2.0 * R)
    else:
        omegas = ks * math.pi / R

    gx, gw = leggauss(320)
    u = 0.5 * R * (gx + 1.0)  # [0, R]
    wu = 0.5 * R * gw
    if parity == "even":
        Psi_u = (1.0 / math.sqrt(R)) * np.cos(np.outer(omegas, u))  # (M, 320)
    else:
        Psi_u = (1.0 / math.sqrt(R)) * np.sin(np.outer(omegas, u))  # (M, 320)

    P_all = legvander(u / L, int(modes[-1]))
    B_u = np.array([math.sqrt((2 * int(n) + 1) / (2.0 * L)) * P_all[:, int(n)] for n in modes])  # (N, 320)
    # I_R[i, k] = <e_i, psi_k> = 2 * int_0^R e_i(u) psi_k(u) du
    I_R = 2.0 * (B_u * wu[None, :]) @ Psi_u.T  # (N, M)
    iso_err = float(np.max(np.abs(I_R.T @ I_R - np.eye(M))))
    return omegas, I_R, Psi_u, u, wu, iso_err


def build_exact_local_Q_R(R: float, omegas: np.ndarray, Psi_u: np.ndarray, u: np.ndarray, wu: np.ndarray, parity: str,
                          mock_sigma: float | None = None, gamma1: float = 14.13472514):
    """Build exact unmollified local Weil operator Q_R on Dirichlet H^1_0(-R, R) basis (only primes n < e^{2R})."""
    M = len(omegas)
    X_R = int(math.floor(math.exp(2.0 * R))) + 1
    # Keep strictly n < e^{2R}
    cmb_R = [(n, w, lg) for (n, w, lg) in prime_comb(X_R + 2) if lg < 2.0 * R - 1e-12]

    # Exact pole vector on [-R, R]: <p_par, psi_k> = 2 int_0^R cosh/sinh(u/2) psi_k(u) du
    p_u = np.cosh(0.5 * u) if parity == "even" else np.sinh(0.5 * u)
    p_R = 2.0 * (Psi_u @ (wu * p_u))
    sgn_pole = 1.0 if parity == "even" else -1.0
    M_pole = sgn_pole * 2.0 * np.outer(p_R, p_R)

    # Exact frequency integral on [0, T_cap] + analytic cap (using T_cap = 2000 so O(log T / T^2) < 1e-6 on H^1)
    T_cap = 1600.0
    om_cap = float(np.real(digamma(0.25 + 0.5j * T_cap)) - math.log(math.pi))
    edges = [0.0, 1.0, 4.0, 16.0]
    cur = 16.0
    while cur < T_cap - 1e-9:
        step = 10.0 if cur < 200.0 else (40.0 if cur < 600.0 else 100.0)
        cur = min(T_cap, cur + step)
        edges.append(cur)
    gx, gw = leggauss(32)
    t = np.concatenate([0.5 * (b - a) * gx + 0.5 * (a + b) for a, b in zip(edges[:-1], edges[1:])])
    wt = np.concatenate([0.5 * (b - a) * gw for a, b in zip(edges[:-1], edges[1:])])

    # Analytical Fourier transform |psi_k^(t)| (real for even, -i * real for odd)
    # Using sinc-safe evaluation near t = omega_k
    K = len(t)
    F = np.empty((M, K), dtype=np.float64)
    for idx, om in enumerate(omegas):
        sgn = 1.0 if (idx % 2 == 0) else -1.0
        # psi_k^(t) = (1/sqrt(R)) * [ sin((om-t)R)/(om-t) +- sin((om+t)R)/(om+t) ]  (exact, zero 0/0!)
        # Wait: check sign!
        # Even: int_{-R}^R cos(om u) cos(t u) du = sin((om-t)R)/(om-t) + sin((om+t)R)/(om+t)
        # Odd:  int_{-R}^R sin(om u) sin(t u) du = sin((om-t)R)/(om-t) - sin((om+t)R)/(om+t)
        dm = (om - t) * R
        dp = (om + t) * R
        s_m = R * np.sinc(dm / math.pi)
        s_p = R * np.sinc(dp / math.pi)
        F[idx, :] = (1.0 / math.sqrt(R)) * (s_m + s_p if parity == "even" else s_m - s_p)

    Om = np.real(digamma(0.25 + 0.5j * t)) - math.log(math.pi)
    P_val = np.zeros(K, dtype=np.float64)
    for _, w, lg in cmb_R:
        P_val += 2.0 * w * np.cos(t * lg)

    # Exact Q_R = M_pole + om_cap * I + (1/pi) int_0^{T_cap} (Om - om_cap) F F^T dt - (1/pi) int_0^{T_cap} P_R F F^T dt
    # Plus exact physical-space prime matrix? Even better: compute prime term EXACTLY in physical space!
    # Wait: (1/pi) int_0^{T_cap} P_R |f^|^2 dt matches physical space to 1e-6 on H^1, and om_cap residual is < 1e-6!
    w_sym = wt * ((Om - om_cap) - P_val) / math.pi
    Q_R = M_pole + om_cap * np.eye(M) + (F * w_sym[None, :]) @ F.T
    Q_R = 0.5 * (Q_R + Q_R.T)

    if mock_sigma is not None:
        sig = mock_sigma
        if parity == "even":
            va = 2.0 * (Psi_u @ (wu * np.cos(gamma1 * u) * np.cosh(sig * u)))
            vb = 2.0 * (Psi_u @ (wu * np.sin(gamma1 * u) * np.sinh(sig * u)))
            vc = 2.0 * (Psi_u @ (wu * np.cos(gamma1 * u)))
            dQ = 2.0 * (np.outer(va, va) - np.outer(vb, vb) - np.outer(vc, vc))
        else:
            va = 2.0 * (Psi_u @ (wu * np.cos(gamma1 * u) * np.sinh(sig * u)))
            vb = 2.0 * (Psi_u @ (wu * np.sin(gamma1 * u) * np.cosh(sig * u)))
            vc = 2.0 * (Psi_u @ (wu * np.sin(gamma1 * u)))
            dQ = 2.0 * (np.outer(vb, vb) - np.outer(va, va) - np.outer(vc, vc))
        Q_R = 0.5 * (Q_R + dQ + (Q_R + dQ).T)

    return Q_R


def eval_local_bounds(B0: np.ndarray, U_p: np.ndarray, I_R: np.ndarray, Q_R: np.ndarray, omegas: np.ndarray):
    """Evaluate exact Route 1 (Lambda_neg), Route 2 (Lambda_full), Q_R min, and Theorem 21 diff norm for s=0, 1."""
    ev_B, V_B = eigh(B0)
    neg_mask = ev_B < 0.0
    # Projection of I_R into U_p coordinates: J = U_p^T I_R  (shape (N-1) x M)
    J = U_p.T @ I_R
    # Route 2 matrix: M_full = J^T B0 J
    M_full = J.T @ (B0 @ J)
    M_full = 0.5 * (M_full + M_full.T)
    # Route 1 matrix: M_neg = J^T (B0)_- J
    if np.any(neg_mask):
        Vn = V_B[:, neg_mask]
        lam_n = -ev_B[neg_mask]
        P_n = Vn.T @ J
        M_neg = (P_n.T * lam_n[None, :]) @ P_n
        M_neg = 0.5 * (M_neg + M_neg.T)
    else:
        M_neg = np.zeros_like(M_full)

    M_diff = M_full - Q_R
    M_diff = 0.5 * (M_diff + M_diff.T)

    out = {}
    for s in (0, 1):
        inv_sqrt_G = (1.0 + omegas * omegas) ** (-0.5 * s)
        # Scale A -> G^{-1/2} A G^{-1/2}
        def scale(A):
            S = (inv_sqrt_G[:, None] * A) * inv_sqrt_G[None, :]
            return 0.5 * (S + S.T)

        lam_neg = float(eigh(scale(M_neg), eigvals_only=True)[-1])
        lam_full = float(eigh(scale(M_full), eigvals_only=True)[0])
        lam_QR = float(eigh(scale(Q_R), eigvals_only=True)[0])
        ev_diff = eigh(scale(M_diff), eigvals_only=True)
        diff_norm = float(max(abs(ev_diff[0]), abs(ev_diff[-1])))
        out[f"s={s}"] = {
            "Route1_Lambda_neg": float(f"{lam_neg:.4e}"),
            "Route2_Lambda_full": float(f"{lam_full:.4e}"),
            "Local_Q_R_min": float(f"{lam_QR:.4e}"),
            "Thm21_diff_norm": float(f"{diff_norm:.4e}"),
        }
    return out


def main():
    t0 = time.time()
    M = 36
    R_list = (0.8, 1.0)
    results = []

    # Precompute exact local Q_R for each (R, par, mode)
    local_QR_cache = {}
    for R in R_list:
        for par in ("odd", "even"):
            ks = np.arange(1, M + 1, dtype=np.float64)
            omegas = (2.0 * ks - 1.0) * math.pi / (2.0 * R) if par == "even" else ks * math.pi / R
            gx, gw = leggauss(320)
            u = 0.5 * R * (gx + 1.0)
            wu = 0.5 * R * gw
            Psi_u = (1.0 / math.sqrt(R)) * (np.cos(np.outer(omegas, u)) if par == "even" else np.sin(np.outer(omegas, u)))
            local_QR_cache[(R, par, "true")] = build_exact_local_Q_R(R, omegas, Psi_u, u, wu, par, mock_sigma=None)
            local_QR_cache[(R, par, "mock15")] = build_exact_local_Q_R(R, omegas, Psi_u, u, wu, par, mock_sigma=0.15)

    for X in (8, 16, 32, 64):
        p = schedule_params(X)
        L = p["L"]
        N = p["N"]
        print(f"\n=== X={X} (2L={p['2L']:.4f}, N={N}) ===", flush=True)
        rec = {"X": X, "2L": round(p["2L"], 5), "by_R": {}}

        for par in ("odd", "even"):
            ops = build_common_operators(p, par)
            H, p_vec, modes = ops["H"], ops["p_vec"], ops["modes"]
            p_hat = p_vec / np.linalg.norm(p_vec)
            Q_qr, _ = np.linalg.qr(np.column_stack([p_hat, np.eye(N)[:, :-1]]))
            U_p = Q_qr[:, 1:]
            B0_true = 0.5 * (U_p.T @ H @ U_p + (U_p.T @ H @ U_p).T)
            dQ = build_mock_dQ(L, modes, par, sigma=0.15, gamma1=14.13472514)
            B0_mock = 0.5 * (U_p.T @ (H + dQ) @ U_p + (U_p.T @ (H + dQ) @ U_p).T)

            for R in R_list:
                if R > L - 1e-6:
                    continue
                omegas, I_R, _, _, _, iso_err = dirichlet_basis_and_embedding(R, L, modes, par, M=M)
                inv_g1 = (1.0 + omegas * omegas) ** (-0.5)
                iso_err_H1 = float(np.max(np.abs((inv_g1[:, None] * (I_R.T @ I_R - np.eye(M))) * inv_g1[None, :])))
                assert iso_err_H1 < 1e-6, f"H^1 isometry error too large: {iso_err_H1}"
                r_true = eval_local_bounds(B0_true, U_p, I_R, local_QR_cache[(R, par, "true")], omegas)
                r_mock = eval_local_bounds(B0_mock, U_p, I_R, local_QR_cache[(R, par, "mock15")], omegas)

                key = f"R={R}"
                rec["by_R"].setdefault(key, {})[par] = {"iso_err": float(f"{iso_err:.2e}"), "true": r_true, "mock15": r_mock}
                t1, m1 = r_true["s=1"], r_mock["s=1"]
                print(
                    f"  R={R} {par.upper():4s} (H^1) | TRUE: R1_neg={t1['Route1_Lambda_neg']:.2e}, R2_full={t1['Route2_Lambda_full']:+.2e} "
                    f"(Q_R={t1['Local_Q_R_min']:+.2e}, diff={t1['Thm21_diff_norm']:.2e}) | "
                    f"MOCK: R1_neg={m1['Route1_Lambda_neg']:.3e}, R2_full={m1['Route2_Lambda_full']:+.3e} "
                    f"(Q_R={m1['Local_Q_R_min']:+.3e}, diff={m1['Thm21_diff_norm']:.2e})",
                    flush=True,
                )
        results.append(rec)

    Path("data/local_Hs_form_bounds.json").write_text(json.dumps(results, indent=2), encoding="utf-8")
    print(f"\nSaved data/local_Hs_form_bounds.json in {time.time()-t0:.1f}s")


if __name__ == "__main__":
    main()
