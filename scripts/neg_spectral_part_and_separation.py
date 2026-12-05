"""Log 37 Step 1 & 2:
1. Measure the exact negative spectral contribution
     N_par(X; f) := < (B_{par, X}^0)_- Pi_X f, Pi_X f > = sum_{lam_k < 0} |lam_k| |<Pi_X f, phi_k>|^2
   (plus near-zero spectral weight W_par^{(tau)}(X; f) = sum_{lam_k < tau} |<Pi_X f, phi_k>|^2)
   across X = 8, 16, 32, 64 in BOTH parities (odd and even), on three fixed compactly supported
   smooth test functions f in C_c^inf(-R, R) (R = 0.8):
     (a) f_bump: smooth bump exp(-1/(1-(u/R)^2)) (even) or (u/R)*bump (odd),
     (b) f_gam1: fixed test tuned to gamma_1 = 14.1347: sin(gamma_1 u)*bump (odd) / cos(gamma_1 u)*bump (even)
                 and ALSO sin(gamma_1 u)*(u/R)*bump (even, to couple directly to b_e(f)!),
     (c) f_low:  low-frequency bump on [-0.8, 0.8] (even: bump, odd: sin(3u)*bump) concentrated in [0, 10].
2. Run the exact same measurements on TWO mock-zero controls (sigma = 0.15 and sigma = 0.08, gamma_1 = 14.1347),
   tracking SEPARATELY:
     - |lambda_mock(X)|  (expected ~ c * X^{sigma}),
     - |<Pi_X f, phi_mock>|^2  (expected ~ c_f * X^{-sigma}),
     - their product |lambda_mock(X)| * |<Pi_X f, phi_mock>|^2  (expected -> c * c_f = Theta_f(1)!),
     - physical-space localization of phi_mock vs true phi_1 (endpoint v <= 0.5 vs bulk v > 0.5),
     - exact symbol S_X(t) = Omega_cap(t) - W_lo(t) P_L(t) and integrand S_X(t)|phi^(t)|^2 on [0, 10], [10, 18], [18, T_0].
"""

from __future__ import annotations

import json
import math
from pathlib import Path
import time

import numpy as np
from numpy.polynomial.legendre import leggauss, legvander
from scipy.linalg import eigh
from scipy.special import digamma, spherical_jn

from probe_tight_frame_gabor import kaiser_hat_unnorm, kaiser_norm_c0, prime_comb
from rank_one_parity_diagnostics import build_common_operators, eval_on_grid, schedule_params
from unified_schur_and_trials import build_mock_dQ


def make_fixed_tests(L: float, modes: np.ndarray, parity: str, R: float = 0.8, gamma1: float = 14.13472514):
    """Build unit-L^2-norm fixed C_c^inf(-R, R) test functions in Legendre basis of given parity."""
    gx, gw = leggauss(256)
    u = 0.5 * R * (gx + 1.0)  # [0, R]
    wu = 0.5 * R * gw
    s = u / R
    bump = np.exp(-1.0 / np.maximum(1.0 - s * s, 1e-12))
    P_all = legvander(u / L, int(modes[-1]))
    B_u = np.array([math.sqrt((2 * int(n) + 1) / (2.0 * L)) * P_all[:, int(n)] for n in modes])

    def proj(fn_pos):
        norm = math.sqrt(2.0 * float(np.sum(wu * fn_pos * fn_pos)))
        fn_pos = fn_pos / norm
        return 2.0 * (B_u @ (wu * fn_pos))

    if parity == "even":
        tests = {
            "f_bump": proj(bump),
            # sin(gamma1 * u) * (u/R) * bump is EVEN and couples strongly to sin(gamma1*u)*sinh(sigma*u)!
            "f_gam1_sin": proj(np.sin(gamma1 * u) * s * bump),
            "f_gam1_cos": proj(np.cos(gamma1 * u) * bump),
        }
    else:
        tests = {
            "f_bump": proj(s * bump),
            # cos(gamma1 * u) * (u/R) * bump is ODD and couples strongly to cos(gamma1*u)*sinh(sigma*u) (va in odd dQ)!
            "f_gam1_cos": proj(np.cos(gamma1 * u) * s * bump),
            "f_gam1_sin": proj(np.sin(gamma1 * u) * bump),
        }
    return tests


def spectral_neg_metrics(B0: np.ndarray, U_p: np.ndarray, p_hat: np.ndarray, tests: dict, modes: np.ndarray, L: float):
    """Compute negative spectral contribution N(X; f) = <(B0)_- Pi_X f, Pi_X f> and mode breakdown."""
    ev, V = eigh(B0)
    # Negative eigenvalues strictly below 0
    neg_mask = ev < 0.0
    n_neg = int(np.sum(neg_mask))
    lam_min = float(ev[0])
    # Also track significant negative modes (< -1e-9) vs stopband-floor negative modes ([-1e-9, 0))
    sig_mask = ev < -1e-9
    n_sig_neg = int(np.sum(sig_mask))

    # Physical-space endpoint vs bulk localization of phi_1 (bottom mode of B0)
    gx, gw = leggauss(300)
    u_q = 0.5 * L * (gx + 1.0)
    wu_q = 0.5 * L * gw
    v_q = L - u_q
    phi1 = U_p @ V[:, 0]
    phi1_q = eval_on_grid(phi1, modes, L, u_q)
    phi1_edge = 2.0 * float(np.sum(wu_q[v_q <= 0.5] * phi1_q[v_q <= 0.5] ** 2))
    phi1_bulk = 2.0 * float(np.sum(wu_q[v_q > 0.5] * phi1_q[v_q > 0.5] ** 2))
    # Also central core |u| <= 0.8 (overlap support with our fixed tests!)
    phi1_core = 2.0 * float(np.sum(wu_q[u_q <= 0.8] * phi1_q[u_q <= 0.8] ** 2))

    per_test = {}
    for name, f_vec in tests.items():
        # Pi_X f in U_p coordinates
        f_perp_coords = U_p.T @ f_vec
        ov = (V.T @ f_perp_coords) ** 2  # |<Pi_X f, phi_k>|^2
        quad_tot = float(np.sum(ev * ov))
        neg_part = float(np.sum((-ev[neg_mask]) * ov[neg_mask])) if n_neg > 0 else 0.0
        sig_neg_part = float(np.sum((-ev[sig_mask]) * ov[sig_mask])) if n_sig_neg > 0 else 0.0
        mode1_ov = float(ov[0])
        mode1_contrib = abs(lam_min) * mode1_ov if lam_min < 0 else 0.0
        # Near-zero spectral weights W^{(tau)} = sum_{lam_k < tau} |<Pi_X f, phi_k>|^2
        w_neg = float(np.sum(ov[neg_mask])) if n_neg > 0 else 0.0
        w_1e3 = float(np.sum(ov[ev < 1e-3]))
        w_1e1 = float(np.sum(ov[ev < 1e-1]))
        per_test[name] = {
            "quad_B0_Pif": round(quad_tot, 6),
            "N_neg_exact": float(f"{neg_part:.4e}"),
            "N_sig_neg_below_1e-9": float(f"{sig_neg_part:.4e}"),
            "mode1_lam": float(f"{lam_min:.4e}"),
            "mode1_ov": float(f"{mode1_ov:.4e}"),
            "mode1_abs_lam_times_ov": float(f"{mode1_contrib:.4e}"),
            "W_neg": float(f"{w_neg:.4e}"),
            "W_below_1e-3": float(f"{w_1e3:.4e}"),
            "W_below_1e-1": round(w_1e1, 5),
        }

    return {
        "n_neg": n_neg,
        "n_sig_neg": n_sig_neg,
        "lam_min3": [float(f"{e:.3e}") for e in ev[:3]],
        "phi1_edge_v<=0.5": round(phi1_edge, 4),
        "phi1_bulk_v>0.5": round(phi1_bulk, 4),
        "phi1_core_u<=0.8": round(phi1_core, 4),
        "tests": per_test,
    }, phi1


def symbol_band_decomposition(p: dict, coeffs: np.ndarray, modes: np.ndarray, parity: str):
    """Decompose <H_X phi, phi> = (1/pi) int_0^inf S_X(t) |phi^(t)|^2 dt across bands
    [0, 2], [2, 10], [10, 18], [18, 40], [40, T_inf], [T_inf, inf),
    and record the symbol S_X(t) min/mean on each band."""
    X, L, delta, h_t = p["X"], p["L"], p["delta"], p["h_t"]
    beta, m1, T_inf = p["beta"], p["m1"], p["T_inf"]
    c0, _, _ = kaiser_norm_c0(delta, beta, h_t)
    cmb = prime_comb(X)
    om_inf = float(np.real(digamma(0.25 + 0.5j * T_inf)) - math.log(math.pi))

    sgns = np.array([(-1) ** (n // 2) if parity == "even" else (-1) ** ((n - 1) // 2) for n in modes], dtype=np.float64)
    scales = sgns * np.sqrt(2.0 * L * (2.0 * modes + 1.0))
    gx, gw = leggauss(48)

    bands = [("[0,2]", 0.0, 2.0), ("[2,10]", 2.0, 10.0), ("[10,18]", 10.0, 18.0), ("[18,40]", 18.0, 40.0), ("[40,T_inf]", 40.0, T_inf)]
    out = {}
    mass_tot = 0.0
    for bname, a, b in bands:
        n_sub = max(1, int(math.ceil((b - a) / 10.0)))
        sub = np.linspace(a, b, n_sub + 1)
        mass, energy = 0.0, 0.0
        s_min, s_max = 1e9, -1e9
        for sa, sb in zip(sub[:-1], sub[1:]):
            t = 0.5 * (sb - sa) * gx + 0.5 * (sa + sb)
            wt = 0.5 * (sb - sa) * gw
            W_lo = np.zeros_like(t)
            for m in range(-(m1 - 1), m1):
                v = c0 * kaiser_hat_unnorm(t - m * h_t, delta, beta)
                W_lo += v * v
            Om = np.real(digamma(0.25 + 0.5j * t)) - math.log(math.pi)
            P_val = np.zeros_like(t)
            for _, w, lg in cmb:
                P_val += 2.0 * w * np.cos(t * lg)
            S_val = Om - W_lo * P_val
            s_min = min(s_min, float(np.min(S_val)))
            s_max = max(s_max, float(np.max(S_val)))
            V = np.array([scales[i] * spherical_jn(int(n), L * t) for i, n in enumerate(modes)])
            fhat2 = (coeffs @ V) ** 2
            mass += float(np.sum(wt * fhat2) / math.pi)
            energy += float(np.sum(wt * S_val * fhat2) / math.pi)
        mass_tot += mass
        out[bname] = {
            "L2_mass": round(mass, 5),
            "H_contrib": round(energy, 6),
            "S_min": round(s_min, 3),
            "S_max": round(s_max, 3),
        }
    rem_mass = max(0.0, float(np.dot(coeffs, coeffs)) - mass_tot)
    out["[T_inf,inf)"] = {"L2_mass": round(rem_mass, 5), "H_contrib_approx": round(om_inf * rem_mass, 6)}
    return out


def main():
    t0 = time.time()
    all_out = []

    for X in (8, 16, 32, 64):
        p = schedule_params(X)
        L = p["L"]
        N = p["N"]
        print(f"\n=== X={X} (2L={p['2L']:.4f}, X^0.15={X**0.15:.3f}, X^0.08={X**0.08:.3f}) ===", flush=True)
        rec = {"X": X, "2L": round(p["2L"], 5), "X_pow_0.15": round(X ** 0.15, 4), "X_pow_0.08": round(X ** 0.08, 4)}

        for par in ("odd", "even"):
            ops = build_common_operators(p, par)
            H, p_vec, modes = ops["H"], ops["p_vec"], ops["modes"]
            p_hat = p_vec / np.linalg.norm(p_vec)
            Q_qr, _ = np.linalg.qr(np.column_stack([p_hat, np.eye(N)[:, :-1]]))
            U_p = Q_qr[:, 1:]
            B0_true = 0.5 * (U_p.T @ H @ U_p + (U_p.T @ H @ U_p).T)

            tests = make_fixed_tests(L, modes, par, R=0.8)
            m_true, phi1_true = spectral_neg_metrics(B0_true, U_p, p_hat, tests, modes, L)

            # Mock controls: sigma = 0.15 and sigma = 0.08
            mocks = {}
            phi1_mock15 = None
            for sig in (0.15, 0.08):
                dQ = build_mock_dQ(L, modes, par, sigma=sig, gamma1=14.13472514)
                B0_m = 0.5 * (U_p.T @ (H + dQ) @ U_p + (U_p.T @ (H + dQ) @ U_p).T)
                mm, phi1_m = spectral_neg_metrics(B0_m, U_p, p_hat, tests, modes, L)
                mocks[f"sigma={sig}"] = mm
                if sig == 0.15:
                    phi1_mock15 = phi1_m

            # Symbol-band decomposition of <H_X phi, phi> on phi1_true and phi1_mock15 (for X = 16, 64)
            sym_decomp = None
            if X in (16, 64):
                sym_decomp = {
                    "phi1_true": symbol_band_decomposition(p, phi1_true, modes, par),
                    "phi1_mock15": symbol_band_decomposition(p, phi1_mock15, modes, par),
                }

            rec[par] = {"true": m_true, "mocks": mocks, "symbol_band_decomp": sym_decomp}

            # Concise summary print
            t_key = "f_gam1_cos" if par == "odd" else "f_gam1_sin"
            mt = m_true["tests"][t_key]
            m15 = mocks["sigma=0.15"]["tests"][t_key]
            mb_t = m_true["tests"]["f_bump"]
            mb_15 = mocks["sigma=0.15"]["tests"]["f_bump"]
            print(
                f"  {par.upper():4s} TRUE | lam1={m_true['lam_min3'][0]:+.2e} (edge={m_true['phi1_edge_v<=0.5']:.3f}, core={m_true['phi1_core_u<=0.8']:.3f}) | "
                f"N(bump)={mb_t['N_neg_exact']:.2e}, N({t_key})={mt['N_neg_exact']:.2e} (W<1e-3: bump={mb_t['W_below_1e-3']:.2e}, gam1={mt['W_below_1e-3']:.2e})",
                flush=True,
            )
            print(
                f"  {par.upper():4s} M.15 | lam1={mocks['sigma=0.15']['lam_min3'][0]:+.4f} (edge={mocks['sigma=0.15']['phi1_edge_v<=0.5']:.3f}, core={mocks['sigma=0.15']['phi1_core_u<=0.8']:.3f}) | "
                f"N(bump)={mb_15['N_neg_exact']:.2e}, N({t_key})={m15['N_neg_exact']:.3e} "
                f"[|lam1|={abs(m15['mode1_lam']):.4f} * ov={m15['mode1_ov']:.3e} = {m15['mode1_abs_lam_times_ov']:.3e}]",
                flush=True,
            )
        all_out.append(rec)

    Path("data/neg_spectral_part_and_separation.json").write_text(json.dumps(all_out, indent=2), encoding="utf-8")
    print(f"\nSaved data/neg_spectral_part_and_separation.json in {time.time()-t0:.1f}s")


if __name__ == "__main__":
    main()
