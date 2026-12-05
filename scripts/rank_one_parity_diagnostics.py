"""Log 36 Step 1: Common-schedule rank-one parity diagnostics for Q_{lo, X}^{arch, cap}
across X = 8, 16, 32, 64 (full spectral resolution on [0, T_inf]).

Common Lemma 14 schedule:
  delta = 1/2  (h_t = 4*pi)
  beta(X) = log(X) + 10   (>= log(X) + 6, satisfies Lemma 14(b))
  m1(X) = ceil(X/4) + 5   (T_0(X) = m1 * 4*pi ~ pi * X, clears main lobe 4*beta(X))
  T_inf(X) = 2 * T_0(X)   (a_tail > T_0/4 > beta(X), E_tail = O(X^{-3/2} log^{3/2} X))
  eta_X = 1 / log(X)      (slow test tolerance; also test 1/log(X)^2, 1e-3, 1e-6)
"""

from __future__ import annotations

import json
import math
from pathlib import Path
import time

import numpy as np
from numpy.polynomial.legendre import leggauss, legvander
from scipy.linalg import eigh, solve
from scipy.special import digamma, iv as bessel_iv, spherical_jn

from probe_tight_frame_gabor import kaiser_hat_unnorm, kaiser_norm_c0, prime_comb


def schedule_params(X: int):
    L = 0.5 * math.log(X)
    delta = 0.5
    h_t = 2.0 * math.pi / delta
    beta = math.log(X) + 10.0
    m1 = math.ceil(X / 4.0) + 5
    T0 = m1 * h_t
    T_inf = 2.0 * T0
    # Full Legendre resolution so 2*N > 1.2 * L * T_inf (or at least well past L*T0)
    N = max(140, int(math.ceil(0.65 * L * T_inf)) + 20)
    return {
        "X": X, "L": L, "2L": 2.0 * L, "delta": delta, "h_t": h_t,
        "beta": beta, "m1": m1, "T0": T0, "T_inf": T_inf, "N": N,
    }


def build_common_operators(params: dict, parity: str):
    X, L, delta, h_t = params["X"], params["L"], params["delta"], params["h_t"]
    beta, m1, T0, T_inf, N = params["beta"], params["m1"], params["T0"], params["T_inf"], params["N"]

    c0, _, _ = kaiser_norm_c0(delta, beta, h_t)
    cmb = prime_comb(X)
    om_inf = float(np.real(digamma(0.25 + 0.5j * T_inf)) - math.log(math.pi))

    # Exact Theorem 10 tail bound
    Delta_tail = T_inf - (m1 - 1) * h_t
    a_tail = 0.5 * delta * Delta_tail
    S_lat_tail = 2.0 * ((c0 * delta) ** 2) * (
        1.0 / (a_tail * a_tail - beta * beta)
        + (1.0 / (2.0 * math.pi * beta)) * math.log((a_tail + beta) / (a_tail - beta))
    )
    A_L = sum(2.0 * w for _, w, _ in cmb)
    E_tail = A_L * S_lat_tail

    edges = [0.0, 0.5, 1.0, 2.0, 4.0]
    cur = 4.0
    while cur < T_inf - 1e-9:
        step = 5.0 if cur < T0 + 60.0 else 12.0
        nxt = min(T_inf, cur + step)
        edges.append(nxt)
        cur = nxt
    gx, gw = leggauss(32)
    t = np.concatenate([0.5 * (b - a) * gx + 0.5 * (a + b) for a, b in zip(edges[:-1], edges[1:])])
    wt = np.concatenate([0.5 * (b - a) * gw for a, b in zip(edges[:-1], edges[1:])])
    K = len(t)

    W_lo = np.zeros(K, dtype=np.float64)
    for m in range(-(m1 - 1), m1):
        v = c0 * kaiser_hat_unnorm(t - m * h_t, delta, beta)
        W_lo += v * v

    Om = np.real(digamma(0.25 + 0.5j * t)) - math.log(math.pi)
    P_val = np.zeros(K, dtype=np.float64)
    for _, w, lg in cmb:
        P_val += 2.0 * w * np.cos(t * lg)

    modes = np.array([2 * k + (0 if parity == "even" else 1) for k in range(N)], dtype=np.int64)
    sgns = np.array([(-1) ** (n // 2) if parity == "even" else (-1) ** ((n - 1) // 2) for n in modes], dtype=np.float64)
    scales = sgns * np.sqrt(2.0 * L * (2.0 * modes + 1.0))
    V = np.array([scales[idx] * spherical_jn(int(n), L * t) for idx, n in enumerate(modes)])

    x_p = 0.5 * L
    i_n = np.sqrt(math.pi / (2.0 * x_p)) * bessel_iv(modes + 0.5, x_p)
    p_vec = 2.0 * np.sqrt(L * (modes + 0.5)) * i_n
    sgn_pole = 1.0 if parity == "even" else -1.0
    M_pole = sgn_pole * 2.0 * np.outer(p_vec, p_vec)

    w_H = wt * ((Om - om_inf) - W_lo * P_val) / math.pi
    H = om_inf * np.eye(N) + (V * w_H[None, :]) @ V.T
    H = 0.5 * (H + H.T)
    Q = H + M_pole
    Q = 0.5 * (Q + Q.T)

    return {
        "H": H, "Q": Q, "p_vec": p_vec, "modes": modes, "om_inf": om_inf,
        "A_L": A_L, "E_tail": E_tail, "S_lat_tail": S_lat_tail,
    }


def eval_on_grid(coeffs: np.ndarray, modes: np.ndarray, L: float, u_grid: np.ndarray) -> np.ndarray:
    """Evaluate f(u) = sum_k coeffs[k] * sqrt((2*n_k + 1)/(2*L)) * P_{n_k}(u/L) on u_grid in [0, L]."""
    max_n = int(modes[-1])
    P = legvander(u_grid / L, max_n)
    norms = np.sqrt((2.0 * modes + 1.0) / (2.0 * L))
    return (P[:, modes] * norms[None, :]) @ coeffs


def main():
    t_start = time.time()
    all_out = []

    # Sample endpoint distances v = L - u for cross-X comparison
    v_sample = [0.0, 0.02, 0.05, 0.1, 0.2, 0.35, 0.5, 0.693147, 1.0, 1.098612, 1.386294, 1.609438, 2.0]

    for X in (8, 16, 32, 64):
        ts = time.time()
        p = schedule_params(X)
        L = p["L"]
        eta_slow = 1.0 / math.log(X)
        eta_med = 1.0 / (math.log(X) ** 2)
        etas = [("1/logX", eta_slow), ("1/logX^2", eta_med), ("1e-3", 1e-3), ("1e-6", 1e-6)]

        # Fine quadrature grid on [0, L] for L^2 region decompositions (2*int_0^L f^2 = ||f||^2)
        gx, gw = leggauss(400)
        u_q = 0.5 * L * (gx + 1.0)
        wu_q = 0.5 * L * gw
        v_q = L - u_q  # endpoint coordinate v = L - u in [0, L]
        v_valid = [v for v in v_sample if v <= L + 1e-9]
        u_samp = np.array([max(0.0, L - v) for v in v_valid])

        print(f"\n=== X={X} (2L={p['2L']:.4f}, beta={p['beta']:.2f}, m1={p['m1']}, T0={p['T0']:.1f}, T_inf={p['T_inf']:.1f}, N={p['N']}, eta=1/logX={eta_slow:.4f}) ===", flush=True)
        rec = {"params": {k: (round(v, 5) if isinstance(v, float) else v) for k, v in p.items()}}

        # ---------------- ODD SECTOR ----------------
        odd = build_common_operators(p, "odd")
        Ho, Qo, po, modes_o = odd["H"], odd["Q"], odd["p_vec"], odd["modes"]
        ev_Ho, V_Ho = eigh(Ho)
        ev_Qo, V_Qo = eigh(Qo)
        po_norm2 = float(np.dot(po, po))

        odd_etas = {}
        u_o_slow = None
        for label, eta in etas:
            Ao = Ho + eta * np.eye(p["N"])
            uo = solve(Ao, po, assume_a="pos")
            val_O2 = 2.0 * float(np.dot(po, uo))
            margin_O2 = 1.0 - val_O2
            # Sherman-Morrison check: S_o(eta) = 2 < (Qo + eta I)^{-1} po, po >
            ov_Qo = (V_Qo.T @ po) ** 2
            S_o = 2.0 * float(np.sum(ov_Qo / (ev_Qo + eta)))
            sm_margin = 1.0 / (1.0 + S_o)
            # Fraction of S_o coming from lowest 1, 3, 10 modes of Qo
            s_top1 = 2.0 * float(ov_Qo[0] / (ev_Qo[0] + eta)) / S_o
            s_top5 = 2.0 * float(np.sum(ov_Qo[:5] / (ev_Qo[:5] + eta))) / S_o
            # Spectral weight of po on bottom 5 modes of Ho
            ov_Ho = (V_Ho.T @ po) ** 2
            ho_top5 = 2.0 * float(np.sum(ov_Ho[:5] / (ev_Ho[:5] + eta))) / val_O2
            odd_etas[label] = {
                "eta": round(eta, 7),
                "c_o": round(float(ev_Ho[0] + eta), 7),
                "2<po,Ao^-1 po>": round(val_O2, 7),
                "margin_1_minus_O2": round(margin_O2, 7),
                "SM_check_diff": float(f"{abs(margin_O2 - sm_margin):.2e}"),
                "S_o_eta": round(S_o, 5),
                "S_o_times_eta": round(S_o * eta, 5),
                "S_o_top1_frac": round(s_top1, 4),
                "S_o_top5_frac": round(s_top5, 4),
                "Ho_top5_O2_frac": round(ho_top5, 4),
                "||u_o||_2": round(float(np.linalg.norm(uo)), 5),
            }
            if label == "1/logX":
                u_o_slow = uo

        # Profile of u_o at eta = 1/logX in endpoint coordinate v = L - u
        uo_q = eval_on_grid(u_o_slow, modes_o, L, u_q)
        po_q = np.sinh(0.5 * u_q)
        uo_norm2 = 2.0 * float(np.sum(wu_q * uo_q * uo_q))
        pair_tot = 2.0 * float(np.sum(wu_q * po_q * uo_q))
        layer_stats_o = {}
        for v_cut in (0.2, 0.5, math.log(2), 1.0):
            if v_cut < L:
                m = v_q <= v_cut
                e_frac = (2.0 * float(np.sum(wu_q[m] * uo_q[m] ** 2))) / uo_norm2
                p_frac = (2.0 * float(np.sum(wu_q[m] * po_q[m] * uo_q[m]))) / pair_tot
                layer_stats_o[f"v<={v_cut:.3f}"] = {"L2_frac": round(e_frac, 4), "pair_frac": round(p_frac, 4)}
        uo_samp = eval_on_grid(u_o_slow, modes_o, L, u_samp)
        # Also inspect lowest eigenvector phi_1^o of H_X^o: where is it localized?
        phi1_o_q = eval_on_grid(V_Ho[:, 0], modes_o, L, u_q)
        phi1_bulk = 2.0 * float(np.sum(wu_q[v_q > 0.5] * phi1_o_q[v_q > 0.5] ** 2))
        phi1_edge = 2.0 * float(np.sum(wu_q[v_q <= 0.5] * phi1_o_q[v_q <= 0.5] ** 2))

        rec["odd"] = {
            "E_tail": float(f"{odd['E_tail']:.3e}"),
            "A_L": round(odd["A_L"], 5),
            "2||po||^2": round(2.0 * po_norm2, 5),
            "Ho_min4": [float(f"{e:.3e}") for e in ev_Ho[:4]],
            "Qo_min4": [float(f"{e:.3e}") for e in ev_Qo[:4]],
            "phi1_Ho_edge_v<=0.5_frac": round(phi1_edge, 4),
            "phi1_Ho_bulk_v>0.5_frac": round(phi1_bulk, 4),
            "etas": odd_etas,
            "u_o_slow_layers": layer_stats_o,
            "u_o_slow_end_val": round(float(uo_samp[0]), 5),
            "u_o_slow_end_val_over_expL2": round(float(uo_samp[0] / math.exp(0.5 * L)), 5),
            "u_o_slow_profile_norm_end": {f"v={v:.3f}": round(float(val / uo_samp[0]), 4) for v, val in zip(v_valid, uo_samp)},
            "u_o_slow_profile_times_expL2": {f"v={v:.3f}": round(float(val * math.exp(0.5 * L)), 4) for v, val in zip(v_valid, uo_samp)},
        }
        print(
            f"  ODD  | Ho_min={ev_Ho[0]:+.2e} | eta=1/logX: margin={odd_etas['1/logX']['margin_1_minus_O2']:.5f}, "
            f"S_o*eta={odd_etas['1/logX']['S_o_times_eta']:.4f}, ||u_o||={odd_etas['1/logX']['||u_o||_2']:.4f}, "
            f"u_o(L)*e^{{L/2}}={uo_samp[0]*math.exp(0.5*L):.4f}, edge(v<=0.5) L2={layer_stats_o['v<=0.500']['L2_frac']:.3f} pair={layer_stats_o['v<=0.500']['pair_frac']:.3f}",
            flush=True,
        )

        # ---------------- EVEN SECTOR ----------------
        even = build_common_operators(p, "even")
        He, Qe, pe, modes_e = even["H"], even["Q"], even["p_vec"], even["modes"]
        ev_He, V_He = eigh(He)
        ev_Qe, V_Qe = eigh(Qe)
        pe_norm2 = float(np.dot(pe, pe))
        pe_hat = pe / math.sqrt(pe_norm2)

        # Exact negative eigenvector w_X of He (also negative eigenvector of A_e = He + eta I!)
        w_X = V_He[:, 0]
        if float(np.dot(w_X, pe_hat)) < 0:
            w_X = -w_X
        b_X = float(np.dot(w_X, pe))
        p_perp = pe - b_X * w_X
        V_perp = V_He[:, 1:]  # orthonormal basis of w_X^\perp
        lam_perp = ev_He[1:]  # eigenvalues of He on w_X^\perp
        c_perp = V_perp.T @ p_perp  # coordinates of p_perp in eigenbasis of D_e

        # Explicit trial-mode Schur complement on span{pe_hat} (+) pe_hat^\perp
        # Build orthonormal basis U_p of pe_hat^\perp via Householder / QR
        Q_qr, _ = np.linalg.qr(np.column_stack([pe_hat, np.eye(p["N"])[:, :-1]]))
        # Ensure first column is +-pe_hat, take remaining N-1 columns orthogonal to pe_hat
        U_p = Q_qr[:, 1:]
        # Verify orthogonality
        assert np.max(np.abs(U_p.T @ pe_hat)) < 1e-12
        He_pp_tilde = float(pe_hat @ (Qe @ pe_hat))  # = <He pe_hat, pe_hat> + 2||pe||^2
        g_vec_coords = U_p.T @ (He @ pe_hat)  # exact off-diagonal vector g_X in U_p basis
        Be_0 = U_p.T @ He @ U_p
        Be_0 = 0.5 * (Be_0 + Be_0.T)
        ev_Be0, V_Be0 = eigh(Be_0)

        even_etas = {}
        u_e_slow = None
        z_schur_slow = None
        for label, eta in etas:
            a_X = -(float(ev_He[0]) + eta)
            c_e = float(lam_perp[0] + eta)
            # D_e^{-1} p_perp = V_perp @ (c_perp / (lam_perp + eta))
            u_e = V_perp @ (c_perp / (lam_perp + eta))
            res_perp = 2.0 * float(np.sum((c_perp ** 2) / (lam_perp + eta)))
            lhs_lift = 2.0 * (b_X ** 2) / a_X
            rhs_lift = 1.0 + res_perp
            lift_margin = lhs_lift - rhs_lift
            # Trial-mode Schur complement at eta:
            alpha_tilde = He_pp_tilde + eta
            ov_g = (V_Be0.T @ g_vec_coords) ** 2
            schur_quad = float(np.sum(ov_g / (ev_Be0 + eta)))
            schur_ratio = schur_quad / alpha_tilde
            schur_margin = 1.0 - schur_ratio
            z_schur = U_p @ (V_Be0 @ ((V_Be0.T @ g_vec_coords) / (ev_Be0 + eta)))
            # Sherman-Morrison check on Qe:
            ov_Qe = (V_Qe.T @ pe) ** 2
            S_e = 2.0 * float(np.sum(ov_Qe / (ev_Qe + eta)))
            even_etas[label] = {
                "eta": round(eta, 7),
                "a_X": round(a_X, 5),
                "c_e_De_min": round(c_e, 7),
                "2|b_X|^2/a_X": round(lhs_lift, 7),
                "1+2<p_perp,De^-1 p_perp>": round(rhs_lift, 7),
                "lift_margin_LHS_minus_RHS": round(lift_margin, 7),
                "||u_e=De^-1 p_perp||_2": round(float(np.linalg.norm(u_e)), 5),
                "trial_alpha_tilde": round(alpha_tilde, 6),
                "trial_Be_min": round(float(ev_Be0[0] + eta), 7),
                "trial_schur_ratio_le_1": round(schur_ratio, 7),
                "trial_schur_margin": round(schur_margin, 7),
                "S_e_eta": round(S_e, 5),
                "S_e_times_eta": round(S_e * eta, 5),
            }
            if label == "1/logX":
                u_e_slow = u_e
                z_schur_slow = z_schur

        # Profiles of w_X - pe_hat, u_e = D_e^{-1} p_perp, and z_schur = B_e^{-1} g_X
        ue_q = eval_on_grid(u_e_slow, modes_e, L, u_q)
        ue_norm2 = 2.0 * float(np.sum(wu_q * ue_q * ue_q))
        ue_samp = eval_on_grid(u_e_slow, modes_e, L, u_samp)
        z_samp = eval_on_grid(z_schur_slow, modes_e, L, u_samp)
        layer_stats_e = {}
        for v_cut in (0.2, 0.5, math.log(2), 1.0):
            if v_cut < L:
                m = v_q <= v_cut
                e_frac = (2.0 * float(np.sum(wu_q[m] * ue_q[m] ** 2))) / ue_norm2
                layer_stats_e[f"v<={v_cut:.3f}"] = {"L2_frac": round(e_frac, 4)}

        rec["even"] = {
            "2||pe||^2": round(2.0 * pe_norm2, 5),
            "He_min4": [float(f"{e:.3e}") for e in ev_He[:4]],
            "Qe_min4": [float(f"{e:.3e}") for e in ev_Qe[:4]],
            "Be0_min3": [float(f"{e:.3e}") for e in ev_Be0[:3]],
            "||p_perp||_2": round(float(np.linalg.norm(p_perp)), 5),
            "||g_X||_2": round(float(np.linalg.norm(g_vec_coords)), 5),
            "He_pp_tilde": round(He_pp_tilde, 6),
            "overlap_wX_pe_frac": round((b_X ** 2) / pe_norm2, 6),
            "etas": even_etas,
            "u_e_slow_layers": layer_stats_e,
            "u_e_slow_end_val": round(float(ue_samp[0]), 5),
            "u_e_slow_profile_norm_end": {f"v={v:.3f}": round(float(val / ue_samp[0]), 4) for v, val in zip(v_valid, ue_samp)},
            "z_schur_slow_end_val": round(float(z_samp[0]), 5),
            "z_schur_profile_norm_end": {f"v={v:.3f}": round(float(val / z_samp[0]), 4) for v, val in zip(v_valid, z_samp)},
        }
        print(
            f"  EVEN | He_min={ev_He[0]:+.4f}, lam2={ev_He[1]:+.2e}, Be0_min={ev_Be0[0]:+.2e} | "
            f"eta=1/logX: lift_margin={even_etas['1/logX']['lift_margin_LHS_minus_RHS']:.5f}, "
            f"trial_schur_margin={even_etas['1/logX']['trial_schur_margin']:.5f}, "
            f"alpha_tilde={even_etas['1/logX']['trial_alpha_tilde']:.4f}, ||g_X||={rec['even']['||g_X||_2']:.4f}, "
            f"u_e edge(v<=0.5)={layer_stats_e['v<=0.500']['L2_frac']:.3f} ({time.time()-ts:.1f}s)",
            flush=True,
        )
        all_out.append(rec)

    Path("data/rank_one_parity_diagnostics.json").write_text(json.dumps(all_out, indent=2), encoding="utf-8")
    print(f"\nSaved data/rank_one_parity_diagnostics.json in {time.time()-t_start:.1f}s")


if __name__ == "__main__":
    main()
