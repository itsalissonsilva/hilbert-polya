"""Log 36 Step 2 & 3: Unified span{p_hat} (+) p_hat^perp Schur complement, analytic trial vectors
with exact residual identity, cross-parity endpoint comparison, and mock-zero barrier test
across X = 8, 16, 32, 64 on the common Lemma 14 schedule."""

from __future__ import annotations

import json
import math
from pathlib import Path
import time

import numpy as np
from numpy.polynomial.legendre import leggauss, legvander
from scipy.linalg import eigh, solve

from rank_one_parity_diagnostics import build_common_operators, eval_on_grid, schedule_params


def build_mock_dQ(L: float, modes: np.ndarray, parity: str, sigma: float = 0.15, gamma1: float = 14.13472514):
    gx, gw = leggauss(256)
    u = 0.5 * L * (gx + 1.0)
    wu = 0.5 * L * gw
    P_all = legvander(u / L, int(modes[-1]))
    B_u = np.array([math.sqrt((2 * int(n) + 1) / (2.0 * L)) * P_all[:, int(n)] for n in modes])
    if parity == "even":
        va = 2.0 * (B_u @ (wu * np.cos(gamma1 * u) * np.cosh(sigma * u)))
        vb = 2.0 * (B_u @ (wu * np.sin(gamma1 * u) * np.sinh(sigma * u)))
        vc = 2.0 * (B_u @ (wu * np.cos(gamma1 * u)))
        dQ = 2.0 * (np.outer(va, va) - np.outer(vb, vb) - np.outer(vc, vc))
    else:
        va = 2.0 * (B_u @ (wu * np.cos(gamma1 * u) * np.sinh(sigma * u)))
        vb = 2.0 * (B_u @ (wu * np.sin(gamma1 * u) * np.cosh(sigma * u)))
        vc = 2.0 * (B_u @ (wu * np.sin(gamma1 * u)))
        dQ = 2.0 * (np.outer(vb, vb) - np.outer(va, va) - np.outer(vc, vc))
    return 0.5 * (dQ + dQ.T)


def schur_block_analysis(H: np.ndarray, Q: np.ndarray, p_vec: np.ndarray, modes: np.ndarray, L: float, eta: float, parity: str):
    N = len(p_vec)
    p_norm2 = float(np.dot(p_vec, p_vec))
    p_hat = p_vec / math.sqrt(p_norm2)

    # Orthonormal basis U_p of p_hat^perp
    Q_qr, _ = np.linalg.qr(np.column_stack([p_hat, np.eye(N)[:, :-1]]))
    U_p = Q_qr[:, 1:]
    assert np.max(np.abs(U_p.T @ p_hat)) < 1e-12

    alpha_0 = float(p_hat @ (Q @ p_hat))
    alpha_tilde = alpha_0 + eta
    g_coords = U_p.T @ (H @ p_hat)  # exact off-diagonal vector in U_p basis (= U_p^T Q p_hat!)
    g_full = U_p @ g_coords
    B0 = U_p.T @ H @ U_p
    B0 = 0.5 * (B0 + B0.T)
    ev_B0, V_B0 = eigh(B0)
    B_min = float(ev_B0[0] + eta)

    # Exact Schur quadratic form <g, B^{-1} g> (only valid when B_min > 0)
    ov_g = (V_B0.T @ g_coords) ** 2
    schur_quad = float(np.sum(ov_g / (ev_B0 + eta))) if B_min > 0 else float("nan")
    schur_ratio = schur_quad / alpha_tilde if B_min > 0 else float("nan")
    crude_norm_ratio = (float(np.dot(g_coords, g_coords)) / B_min) / alpha_tilde if B_min > 0 else float("nan")
    z_exact = U_p @ (V_B0 @ ((V_B0.T @ g_coords) / (ev_B0 + eta))) if B_min > 0 else np.zeros(N)

    # Analytic 1-parameter & 2-parameter boundary-layer trial vectors for z = B^{-1} g:
    # Since B = om_inf I + ..., try:
    #   (a) z^(0) = 0  (corresponds to pure v_o^(0) = p_o / (2||p_o||^2 + alpha_tilde) in odd!)
    #   (b) z^(1) = gamma_1 * g_coords  (1-step Richardson/steepest-descent trial in B!)
    #       Exact optimal gamma_1 = ||g||^2 / <g, B g> (completely explicit, requires NO inversion!)
    Bg_coords = B0 @ g_coords + eta * g_coords
    g_norm2 = float(np.dot(g_coords, g_coords))
    gBg = float(np.dot(g_coords, Bg_coords))
    gamma1 = g_norm2 / gBg
    z1_coords = gamma1 * g_coords
    r1_coords = g_coords - (B0 @ z1_coords + eta * z1_coords)
    # Exact residual identity for <g, B^{-1} g>:
    #   <g, B^{-1} g> = 2<g, z1> - <z1, B z1> + <r1, B^{-1} r1> <= (g_norm2^2 / gBg) + ||r1||^2 / B_min!
    schur_ub_z1 = (g_norm2 ** 2 / gBg) + (float(np.dot(r1_coords, r1_coords)) / B_min if B_min > 0 else float("nan"))
    schur_ratio_ub_z1 = schur_ub_z1 / alpha_tilde if B_min > 0 else float("nan")

    #   (c) 2-step Krylov trial z^(2) in span{g, B g} (explicit 2x2 solve, NO inversion!)
    B2g_coords = B0 @ Bg_coords + eta * Bg_coords
    K2 = np.column_stack([g_coords, Bg_coords])
    G2 = K2.T @ (B0 @ K2 + eta * K2)
    rhs2 = K2.T @ g_coords
    c2 = solve(G2, rhs2)
    z2_coords = K2 @ c2
    r2_coords = g_coords - (B0 @ z2_coords + eta * z2_coords)
    schur_ub_z2 = float(2.0 * np.dot(g_coords, z2_coords) - np.dot(z2_coords, B0 @ z2_coords + eta * z2_coords)) + (
        float(np.dot(r2_coords, r2_coords)) / B_min if B_min > 0 else float("nan")
    )
    schur_ratio_ub_z2 = schur_ub_z2 / alpha_tilde if B_min > 0 else float("nan")

    #   (d) Explicit physical-space analytic trial vector for odd v_o = c0 * p_o + c1 * phi_bdry
    #       where phi_bdry(u) = sinh(u/2) * exp(-k*(L - |u|)) projected to p_hat^perp (boundary layer!)
    gx_u, gw_u = leggauss(256)
    u_q = 0.5 * L * (gx_u + 1.0)
    wu_q = 0.5 * L * gw_u
    P_all = legvander(u_q / L, int(modes[-1]))
    B_u = np.array([math.sqrt((2 * int(n) + 1) / (2.0 * L)) * P_all[:, int(n)] for n in modes])
    v_q = L - u_q
    # Boundary-layer dictionary in endpoint coordinate v = L - u: exp(-v/w) for w in {0.02, 0.08, 0.3}
    # multiplied by sign(u) for odd, 1 for even (automatically parity-respecting on [0, L] via B_u!)
    bdry_vecs = []
    for decay in (30.0, 8.0, 2.0):
        fn = np.exp(-decay * v_q)
        vec = 2.0 * (B_u @ (wu_q * fn))
        # Project to p_hat^perp
        vec_p = U_p.T @ vec
        bdry_vecs.append(vec_p / (np.linalg.norm(vec_p) + 1e-30))
    Kb = np.column_stack(bdry_vecs)
    Gb = Kb.T @ (B0 @ Kb + eta * Kb)
    cb = solve(Gb + 1e-15 * np.eye(3), Kb.T @ g_coords)
    zb_coords = Kb @ cb
    rb_coords = g_coords - (B0 @ zb_coords + eta * zb_coords)
    schur_ub_bdry = float(2.0 * np.dot(g_coords, zb_coords) - np.dot(zb_coords, B0 @ zb_coords + eta * zb_coords)) + (
        float(np.dot(rb_coords, rb_coords)) / B_min if B_min > 0 else float("nan")
    )
    schur_ratio_ub_bdry = schur_ub_bdry / alpha_tilde if B_min > 0 else float("nan")

    # Also test exact prompt residual identity directly on A_o = H_o + eta I (for odd):
    #   v_o^(0) = p_o / (2||p_o||^2 + alpha_tilde)
    #   v_o^(1) = v_o^(0) - (||p_o|| / (2||p_o||^2 + alpha_tilde)) * (U_p @ z1_coords)
    odd_direct = None
    if parity == "odd":
        Ao = H + eta * np.eye(N)
        c_o = float(eigh(Ao, eigvals_only=True)[0])
        denom = 2.0 * p_norm2 + alpha_tilde
        v0 = p_vec / denom
        r0 = p_vec - Ao @ v0
        val0_main = 2.0 * (2.0 * float(np.dot(p_vec, v0)) - float(v0 @ (Ao @ v0)))
        val0_res_ub = 2.0 * float(np.dot(r0, r0)) / c_o if c_o > 0 else float("nan")

        v1 = v0 - (math.sqrt(p_norm2) / denom) * (U_p @ z1_coords)
        r1 = p_vec - Ao @ v1
        val1_main = 2.0 * (2.0 * float(np.dot(p_vec, v1)) - float(v1 @ (Ao @ v1)))
        val1_res_ub = 2.0 * float(np.dot(r1, r1)) / c_o if c_o > 0 else float("nan")

        v2 = v0 - (math.sqrt(p_norm2) / denom) * (U_p @ z2_coords)
        r2 = p_vec - Ao @ v2
        val2_main = 2.0 * (2.0 * float(np.dot(p_vec, v2)) - float(v2 @ (Ao @ v2)))
        val2_res_ub = 2.0 * float(np.dot(r2, r2)) / c_o if c_o > 0 else float("nan")

        odd_direct = {
            "c_o": round(c_o, 6),
            "v0_main_2quad": round(val0_main, 6),
            "v0_res_ub_2r2_over_co": round(val0_res_ub, 6),
            "v0_total_ub_le_1_needed": round(val0_main + val0_res_ub, 6),
            "v1_total_ub_le_1_needed": round(val1_main + val1_res_ub, 6),
            "v2_total_ub_le_1_needed": round(val2_main + val2_res_ub, 6),
            "||r0||_2": round(float(np.linalg.norm(r0)), 6),
            "||r1||_2": round(float(np.linalg.norm(r1)), 6),
            "||r2||_2": round(float(np.linalg.norm(r2)), 6),
        }

    # Physical-space profiles of g_full and z_exact in endpoint coordinate v = L - u
    v_samp = [v for v in (0.0, 0.02, 0.05, 0.1, 0.2, 0.35, 0.5, 0.693147, 1.0) if v <= L + 1e-9]
    u_samp = np.array([max(0.0, L - v) for v in v_samp])
    g_prof = eval_on_grid(g_full, modes, L, u_samp)
    z_prof = eval_on_grid(z_exact, modes, L, u_samp)

    return {
        "alpha_0=<Q phat,phat>": round(alpha_0, 6),
        "alpha_tilde": round(alpha_tilde, 6),
        "||g_X||_2": round(math.sqrt(g_norm2), 5),
        "B0_min": float(f"{ev_B0[0]:.3e}"),
        "B_min": round(B_min, 6),
        "exact_schur_quad": round(schur_quad, 6),
        "exact_schur_ratio_le_1": round(schur_ratio, 6),
        "crude_norm_ratio_z0": round(crude_norm_ratio, 6),
        "richardson_z1_ratio_ub": round(schur_ratio_ub_z1, 6),
        "krylov2_z2_ratio_ub": round(schur_ratio_ub_z2, 6),
        "bdry3_exp_ratio_ub": round(schur_ratio_ub_bdry, 6),
        "||r1_schur||_2": round(float(np.linalg.norm(r1_coords)), 5),
        "||r2_schur||_2": round(float(np.linalg.norm(r2_coords)), 5),
        "odd_direct_residual_id": odd_direct,
        "g_profile_at_v": {f"v={v:.3f}": round(float(val), 4) for v, val in zip(v_samp, g_prof)},
        "z_profile_at_v": {f"v={v:.3f}": round(float(val), 4) for v, val in zip(v_samp, z_prof)},
    }


def main():
    t0 = time.time()
    out = []
    for X in (8, 16, 32, 64):
        p = schedule_params(X)
        L = p["L"]
        eta = 1.0 / math.log(X)
        print(f"\n=== X={X} (2L={p['2L']:.4f}, eta=1/logX={eta:.4f}) ===", flush=True)
        rec = {"X": X, "2L": round(p["2L"], 5), "eta": round(eta, 6), "true": {}, "mock_sigma_0.15": {}}

        for par in ("odd", "even"):
            ops = build_common_operators(p, par)
            H, Q, p_vec, modes = ops["H"], ops["Q"], ops["p_vec"], ops["modes"]
            res_true = schur_block_analysis(H, Q, p_vec, modes, L, eta, par)
            rec["true"][par] = res_true

            # Mock-zero perturbation (sigma=0.15, gamma1=14.1347)
            dQ = build_mock_dQ(L, modes, par, sigma=0.15, gamma1=14.13472514)
            H_m = 0.5 * (H + dQ + (H + dQ).T)
            Q_m = 0.5 * (Q + dQ + (Q + dQ).T)
            res_mock = schur_block_analysis(H_m, Q_m, p_vec, modes, L, eta, par)
            # Also check mock at smaller eta = 0.01 (since at eta=1/logX=0.24, -0.14 eigenvalue is still > -0.24!)
            res_mock_001 = schur_block_analysis(H_m, Q_m, p_vec, modes, L, 0.01, par)
            rec["mock_sigma_0.15"][par] = {
                "at_eta_1_over_logX": {k: res_mock[k] for k in ("alpha_0=<Q phat,phat>", "||g_X||_2", "B0_min", "exact_schur_ratio_le_1", "richardson_z1_ratio_ub")},
                "at_eta_0.01": {k: res_mock_001[k] for k in ("B0_min", "B_min", "exact_schur_ratio_le_1")},
            }

            print(
                f"  TRUE {par.upper():4s} | alpha0={res_true['alpha_0=<Q phat,phat>']:.4f}, ||g||={res_true['||g_X||_2']:.4f}, "
                f"B0_min={res_true['B0_min']:+.2e} | schur_ratio: exact={res_true['exact_schur_ratio_le_1']:.4f}, "
                f"z0(crude)={res_true['crude_norm_ratio_z0']:.4f}, z1(Rich)={res_true['richardson_z1_ratio_ub']:.4f}, "
                f"z2(Kryl2)={res_true['krylov2_z2_ratio_ub']:.4f}, bdry3={res_true['bdry3_exp_ratio_ub']:.4f}",
                flush=True,
            )
            if par == "odd":
                od = res_true["odd_direct_residual_id"]
                print(
                    f"            | direct odd residual id (<=1 needed): v0={od['v0_total_ub_le_1_needed']:.5f}, "
                    f"v1(Rich)={od['v1_total_ub_le_1_needed']:.5f}, v2(Kryl2)={od['v2_total_ub_le_1_needed']:.5f}",
                    flush=True,
                )
            print(
                f"  MOCK {par.upper():4s} | B0_min={res_mock['B0_min']:+.4f} (WAS 0!), alpha0={res_mock['alpha_0=<Q phat,phat>']:.4f}, "
                f"||g||={res_mock['||g_X||_2']:.4f}, schur(eta=1/logX)={res_mock['exact_schur_ratio_le_1']:.4f}, "
                f"B_min(eta=0.01)={res_mock_001['B_min']:+.4f}",
                flush=True,
            )
        out.append(rec)

    Path("data/unified_schur_and_trials.json").write_text(json.dumps(out, indent=2), encoding="utf-8")
    print(f"\nSaved data/unified_schur_and_trials.json in {time.time()-t0:.1f}s")


if __name__ == "__main__":
    main()
