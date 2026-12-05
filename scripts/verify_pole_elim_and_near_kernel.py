"""Log 36 Step 3:
1. Numerically verify Theorem 18's exact physical-space identity for ((K_pole - P_L) * p_par)(u)
   in BOTH even and odd parities, and measure fixed-test convergence
   Q_{lo, X}^{arch, cap}(f, f) - <B_{par, X}^0 f_perp, f_perp> -> 0 on fixed smooth f.
2. Characterize the actual near-zero / near-negative subspace of B_o^0 and B_e^0 (and the mock-zero
   offending eigenvector): physical-space bulk/edge fraction AND Fourier-space energy distribution
   across [0, 10], [10, 18] (around gamma_1 = 14.1347!), [18, T_0], [T_0, inf].
3. Quantify the exact relation between the uncapped jump-Laplacian form E_L - (A_L - Omega(0))I
   and the capped/mollified operator H_X on both the bottom eigenmode phi_1 and the coupling vector g_X.
4. Check higher Krylov (m=1,2,3) and frequency-preconditioned trial vectors across X = 8, 16, 32, 64.
"""

from __future__ import annotations

import json
import math
from pathlib import Path
import time

import numpy as np
from numpy.polynomial.legendre import leggauss, legvander
from scipy.linalg import eigh, solve
from scipy.special import digamma, spherical_jn

from probe_tight_frame_gabor import prime_comb
from rank_one_parity_diagnostics import build_common_operators, eval_on_grid, schedule_params
from unified_schur_and_trials import build_mock_dQ


def chebyshev_psi_and_mertens(y: float, cmb):
    """Exact psi(y) = sum_{n <= y} Lambda(n) and M(y) = sum_{n <= y} Lambda(n)/n from prime_comb."""
    # Note: in prime_comb(X), w = Lambda(n) / sqrt(n) and lg = log(n), so Lambda(n) = w * exp(lg/2)
    psi_val = 0.0
    mert_val = 0.0
    for n, w, lg in cmb:
        if n <= y + 1e-12:
            lam = w * math.sqrt(n)
            psi_val += lam
            mert_val += lam / n
    return psi_val, mert_val


def verify_exact_pole_minus_prime_identity(X: int):
    L = 0.5 * math.log(X)
    cmb = prime_comb(X)
    u_test = np.linspace(0.05 * L, 0.95 * L, 9)
    max_err = {}
    for par in ("even", "odd"):
        errs = []
        for u in u_test:
            # Direct evaluation of (K_pole - P_L) * p_par at u
            if par == "even":
                kp = math.cosh(0.5 * u) * (math.exp(L) - math.exp(-L) + 2.0 * L)
                pl = 0.0
                for n, w, lg in cmb:
                    if abs(u - lg) <= L + 1e-12:
                        pl += w * math.cosh(0.5 * (u - lg))
                    if abs(u + lg) <= L + 1e-12:
                        pl += w * math.cosh(0.5 * (u + lg))
                psi_m, mert_m = chebyshev_psi_and_mertens(math.exp(L - u), cmb)
                psi_p, mert_p = chebyshev_psi_and_mertens(math.exp(L + u), cmb)
                formula = (
                    0.5 * math.exp(0.5 * u) * ((math.exp(L - u) - psi_m) + (2.0 * L - math.exp(-L) - mert_p))
                    + 0.5 * math.exp(-0.5 * u) * ((math.exp(L + u) - psi_p) + (2.0 * L - math.exp(-L) - mert_m))
                )
            else:
                kp = -math.sinh(0.5 * u) * (math.exp(L) - math.exp(-L) - 2.0 * L)
                pl = 0.0
                for n, w, lg in cmb:
                    if abs(u - lg) <= L + 1e-12:
                        pl += w * math.sinh(0.5 * (u - lg))
                    if abs(u + lg) <= L + 1e-12:
                        pl += w * math.sinh(0.5 * (u + lg))
                psi_m, mert_m = chebyshev_psi_and_mertens(math.exp(L - u), cmb)
                psi_p, mert_p = chebyshev_psi_and_mertens(math.exp(L + u), cmb)
                formula = (
                    0.5 * math.exp(0.5 * u) * ((math.exp(L - u) - psi_m) + (2.0 * L + math.exp(-L) - mert_p))
                    - 0.5 * math.exp(-0.5 * u) * ((math.exp(L + u) - psi_p) + (2.0 * L + math.exp(-L) - mert_m))
                )
            errs.append(abs((kp - pl) - formula))
        max_err[par] = float(f"{max(errs):.2e}")
    return max_err


def fourier_band_energies(coeffs: np.ndarray, modes: np.ndarray, L: float, parity: str, T0: float):
    """Compute fraction of ||f||_2^2 in Fourier bands [0, 10], [10, 18], [18, 40], [40, T0], [T0, inf)."""
    # Use composite GL quadrature on [0, max(T0 + 60, 200)]
    Tmax = max(T0 + 60.0, 200.0)
    edges = [0.0, 10.0, 18.0, 40.0, T0, Tmax]
    gx, gw = leggauss(64)
    sgns = np.array([(-1) ** (n // 2) if parity == "even" else (-1) ** ((n - 1) // 2) for n in modes], dtype=np.float64)
    scales = sgns * np.sqrt(2.0 * L * (2.0 * modes + 1.0))

    band_names = ["[0,10]", "[10,18]", "[18,40]", "[40,T0]", "[T0,Tmax]"]
    out = {}
    tot = 0.0
    for name, a, b in zip(band_names, edges[:-1], edges[1:]):
        # Subdivide wide intervals
        n_sub = max(1, int(math.ceil((b - a) / 15.0)))
        sub = np.linspace(a, b, n_sub + 1)
        val = 0.0
        for sa, sb in zip(sub[:-1], sub[1:]):
            t = 0.5 * (sb - sa) * gx + 0.5 * (sa + sb)
            wt = 0.5 * (sb - sa) * gw
            V = np.array([scales[i] * spherical_jn(int(n), L * t) for i, n in enumerate(modes)])
            fhat = coeffs @ V  # real (even) or imaginary magnitude (odd)
            val += float(np.sum(wt * (fhat ** 2)) / math.pi)
        out[name] = round(val, 5)
        tot += val
    out["tail_above_Tmax"] = round(max(0.0, float(np.dot(coeffs, coeffs)) - tot), 5)
    return out


def fixed_bump_coeffs(L: float, modes: np.ndarray, parity: str, R: float = 0.8):
    """Fixed C_c^inf bump supported on [-R, R] (even: exp(-1/(1-(u/R)^2)), odd: (u/R)*bump), unit L^2 norm."""
    gx, gw = leggauss(256)
    u = 0.5 * R * (gx + 1.0)  # [0, R]
    wu = 0.5 * R * gw
    s = u / R
    bump = np.exp(-1.0 / np.maximum(1.0 - s * s, 1e-12))
    fn = bump if parity == "even" else s * bump
    norm = math.sqrt(2.0 * float(np.sum(wu * fn * fn)))
    fn = fn / norm
    P_all = legvander(u / L, int(modes[-1]))
    B_u = np.array([math.sqrt((2 * int(n) + 1) / (2.0 * L)) * P_all[:, int(n)] for n in modes])
    return 2.0 * (B_u @ (wu * fn))


def main():
    t0 = time.time()
    print("=== [1] Exact Physical-Space Identity ((K_pole - P_L) * p_par)(u) Verification ===", flush=True)
    id_errs = {}
    for X in (8, 16, 32, 64):
        e = verify_exact_pole_minus_prime_identity(X)
        id_errs[str(X)] = e
        print(f"  X={X:2d}: max_abs_err even={e['even']:.2e}, odd={e['odd']:.2e}", flush=True)

    print("\n=== [2] Theorem 18 Fixed-Test Pole Elimination, Near-Kernel Fourier Spectra, & Krylov m=1..3 ===", flush=True)
    results = {"identity_errors": id_errs, "cases": []}

    for X in (8, 16, 32, 64):
        p = schedule_params(X)
        L = p["L"]
        eta = 1.0 / math.log(X)
        rec = {"X": X, "2L": round(p["2L"], 5), "eta": round(eta, 6)}

        for par in ("odd", "even"):
            ops = build_common_operators(p, par)
            H, Q, p_vec, modes = ops["H"], ops["Q"], ops["p_vec"], ops["modes"]
            N = len(p_vec)
            p_hat = p_vec / np.linalg.norm(p_vec)
            Q_qr, _ = np.linalg.qr(np.column_stack([p_hat, np.eye(N)[:, :-1]]))
            U_p = Q_qr[:, 1:]

            B0 = 0.5 * (U_p.T @ H @ U_p + (U_p.T @ H @ U_p).T)
            ev_B0, V_B0 = eigh(B0)
            phi1_true = U_p @ V_B0[:, 0]

            # Fixed smooth test function f on [-0.8, 0.8]
            f_vec = fixed_bump_coeffs(L, modes, par, R=0.8)
            c_X = float(np.dot(f_vec, p_hat))
            f_perp = f_vec - c_X * p_hat
            Q_f = float(f_vec @ (Q @ f_vec))
            B_fperp = float(f_perp @ (H @ f_perp))
            pole_elim_diff = abs(Q_f - B_fperp)

            # Fourier bands of phi1_true (bottom mode of B0) and g_X
            g_coords = U_p.T @ (H @ p_hat)
            g_full = U_p @ g_coords
            g_unit = g_full / np.linalg.norm(g_full)
            fb_phi1 = fourier_band_energies(phi1_true, modes, L, par, p["T0"])
            fb_g = fourier_band_energies(g_unit, modes, L, par, p["T0"])

            # Mock-zero negative eigenvector of B0 + dQ
            dQ = build_mock_dQ(L, modes, par, sigma=0.15, gamma1=14.13472514)
            B0_m = 0.5 * (U_p.T @ (H + dQ) @ U_p + (U_p.T @ (H + dQ) @ U_p).T)
            ev_Bm, V_Bm = eigh(B0_m)
            phi1_mock = U_p @ V_Bm[:, 0]
            fb_mock = fourier_band_energies(phi1_mock, modes, L, par, p["T0"])

            # Krylov m = 1, 2, 3 residual bounds for Schur ratio <g, B^{-1} g> / alpha_tilde at eta = 1/logX
            B_eta = B0 + eta * np.eye(N - 1)
            B_min = float(ev_B0[0] + eta)
            alpha_tilde = float(p_hat @ (Q @ p_hat)) + eta
            krylov_ratios = {}
            K_cols = [g_coords]
            for m in (1, 2, 3):
                if m > 1:
                    K_cols.append(B_eta @ K_cols[-1])
                # Orthonormalize K_cols for numerical stability
                Qm, _ = np.linalg.qr(np.column_stack(K_cols))
                Gm = Qm.T @ (B_eta @ Qm)
                cm = solve(Gm, Qm.T @ g_coords)
                zm = Qm @ cm
                rm = g_coords - B_eta @ zm
                ub = float(2.0 * np.dot(g_coords, zm) - np.dot(zm, B_eta @ zm)) + float(np.dot(rm, rm)) / B_min
                krylov_ratios[f"m={m}"] = {
                    "ratio_ub": round(ub / alpha_tilde, 6),
                    "||r_m||_2": round(float(np.linalg.norm(rm)), 5),
                }

            rec[par] = {
                "fixed_bump_Q_f": round(Q_f, 6),
                "fixed_bump_B0_fperp": round(B_fperp, 6),
                "fixed_bump_c_X": round(c_X, 6),
                "fixed_bump_elim_diff": float(f"{pole_elim_diff:.3e}"),
                "phi1_true_fourier_bands": fb_phi1,
                "g_unit_fourier_bands": fb_g,
                "phi1_mock_eig": round(float(ev_Bm[0]), 5),
                "phi1_mock_fourier_bands": fb_mock,
                "krylov_schur_ratios": krylov_ratios,
            }
            print(
                f"  X={X:2d} {par.upper():4s} | elim_diff={pole_elim_diff:.2e} (c_X={c_X:+.4f}) | "
                f"phi1[0,10]={fb_phi1['[0,10]']:.3f} [10,18]={fb_phi1['[10,18]']:.3f} | "
                f"mock[10,18]={fb_mock['[10,18]']:.3f} (eig={ev_Bm[0]:+.4f}) | "
                f"g[40,inf]={1.0 - fb_g['[0,10]'] - fb_g['[10,18]'] - fb_g['[18,40]']:.3f} | "
                f"Kryl(1,2,3)={krylov_ratios['m=1']['ratio_ub']:.3f}/{krylov_ratios['m=2']['ratio_ub']:.3f}/{krylov_ratios['m=3']['ratio_ub']:.3f}",
                flush=True,
            )
        results["cases"].append(rec)

    Path("data/pole_elim_and_near_kernel.json").write_text(json.dumps(results, indent=2), encoding="utf-8")
    print(f"\nSaved data/pole_elim_and_near_kernel.json in {time.time()-t0:.1f}s")


if __name__ == "__main__":
    main()
