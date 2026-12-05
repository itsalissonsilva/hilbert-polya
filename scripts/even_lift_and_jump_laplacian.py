"""Log 36 Step 4:
1. Test explicit trial vectors v_e (Richardson m=1, Krylov m=2,3) for D_e^{-1} p_perp in the
   exact-eigenvector even lift inequality 2|b_X|^2/a_X >= 1 + 2<p_perp, D_e^{-1} p_perp>
   at both eta = 1/log(X) and eta = 1/log(X)^2 across X = 8, 16, 32, 64.
2. Compare Krylov m=1,2,3 in the unified Schur complement at eta = 1/log(X)^2 as well as 1/log(X),
   and test the exact odd-sector Galerkin-shifted trial vector
     v_o = (s / (D - <g, z>)) * (p_hat - z)  in the prompt's direct residual identity!
3. Quantify the exact jump-Laplacian identity components (E_L(f), (A_L - Omega(0))||f||^2,
   archimedean cap loss, prime mollification diff) on phi_1 and g_unit across X = 8, 16, 32, 64.
"""

from __future__ import annotations

import json
import math
from pathlib import Path
import time

import numpy as np
from scipy.linalg import eigh, solve
from scipy.special import digamma

from rank_one_parity_diagnostics import build_common_operators, schedule_params


def krylov_residual_ub(M: np.ndarray, rhs: np.ndarray, c_min: float, max_m: int = 3):
    """For SPD M >= c_min I, compute exact upper bounds on <rhs, M^{-1} rhs> using
    m = 0, 1, ..., max_m Krylov Ritz/Galerkin trial vectors z_m in span{rhs, M rhs, ...}:
      <rhs, M^{-1} rhs> = <rhs, z_m> + <r_m, M^{-1} r_m> <= <rhs, z_m> + ||r_m||^2 / c_min."""
    out = {}
    r0_n2 = float(np.dot(rhs, rhs))
    out["m=0"] = {"main": 0.0, "res_ub": r0_n2 / c_min, "total_ub": r0_n2 / c_min, "||r||": math.sqrt(r0_n2)}
    cols = [rhs]
    for m in range(1, max_m + 1):
        if m > 1:
            cols.append(M @ cols[-1])
        Qm, _ = np.linalg.qr(np.column_stack(cols))
        Gm = Qm.T @ (M @ Qm)
        cm = solve(Gm, Qm.T @ rhs)
        zm = Qm @ cm
        rm = rhs - M @ zm
        main_val = float(2.0 * np.dot(rhs, zm) - np.dot(zm, M @ zm))
        res_ub = float(np.dot(rm, rm)) / c_min
        out[f"m={m}"] = {
            "main": round(main_val, 7),
            "res_ub": round(res_ub, 7),
            "total_ub": round(main_val + res_ub, 7),
            "||r||": round(float(np.linalg.norm(rm)), 6),
        }
    return out


def main():
    t0 = time.time()
    om0 = float(np.real(digamma(0.25)) - math.log(math.pi))
    all_rows = []

    for X in (8, 16, 32, 64):
        p = schedule_params(X)
        N = p["N"]
        etas = [("1/logX", 1.0 / math.log(X)), ("1/logX^2", 1.0 / (math.log(X) ** 2))]
        rec = {"X": X, "2L": round(p["2L"], 5), "Omega_0": round(om0, 6)}

        # --- EVEN: exact-eigenvector lift trials + unified Schur trials ---
        ev_ops = build_common_operators(p, "even")
        He, Qe, pe = ev_ops["H"], ev_ops["Q"], ev_ops["p_vec"]
        ev_He, V_He = eigh(He)
        w_X = V_He[:, 0]
        if float(np.dot(w_X, pe)) < 0:
            w_X = -w_X
        b_X = float(np.dot(w_X, pe))
        p_perp = pe - b_X * w_X
        V_perp = V_He[:, 1:]
        p_perp_coords = V_perp.T @ p_perp
        De_0 = np.diag(ev_He[1:])

        pe_hat = pe / np.linalg.norm(pe)
        Q_qr, _ = np.linalg.qr(np.column_stack([pe_hat, np.eye(N)[:, :-1]]))
        U_e = Q_qr[:, 1:]
        Be_0 = 0.5 * (U_e.T @ He @ U_e + (U_e.T @ He @ U_e).T)
        g_e = U_e.T @ (He @ pe_hat)
        ev_Be0 = eigh(Be_0, eigvals_only=True)
        alpha0_e = float(pe_hat @ (Qe @ pe_hat))

        # --- ODD: unified Schur trials + exact Galerkin-shifted odd residual identity ---
        od_ops = build_common_operators(p, "odd")
        Ho, Qo, po = od_ops["H"], od_ops["Q"], od_ops["p_vec"]
        ev_Ho, V_Ho = eigh(Ho)
        po_norm2 = float(np.dot(po, po))
        po_hat = po / math.sqrt(po_norm2)
        Q_qro, _ = np.linalg.qr(np.column_stack([po_hat, np.eye(N)[:, :-1]]))
        U_o = Q_qro[:, 1:]
        Bo_0 = 0.5 * (U_o.T @ Ho @ U_o + (U_o.T @ Ho @ U_o).T)
        g_o = U_o.T @ (Ho @ po_hat)
        ev_Bo0 = eigh(Bo_0, eigvals_only=True)
        alpha0_o = float(po_hat @ (Qo @ po_hat))

        # Jump-Laplacian gap summary on H_o (odd):
        # E_L^{cap,lo}(f) := H_X^o(f,f) + (A_L - Omega(0)) ||f||^2
        # Check exact shift A_L - Omega(0) and bottom eigenvalue of H_X^o
        shift_gap = od_ops["A_L"] - om0
        rec["jump_laplacian"] = {
            "A_L": round(od_ops["A_L"], 5),
            "A_L_minus_Omega0": round(shift_gap, 5),
            "om_inf": round(od_ops["om_inf"], 5),
            "Ho_min": float(f"{ev_Ho[0]:.3e}"),
            "He_lam2": float(f"{ev_He[1]:.3e}"),
            "E_L_cap_lo_odd_min": round(shift_gap + float(ev_Ho[0]), 5),
            "E_L_cap_lo_even_lam2": round(shift_gap + float(ev_He[1]), 5),
            "g_o_rayleigh_in_Bo0": round(float(g_o @ (Bo_0 @ g_o)) / float(np.dot(g_o, g_o)), 4),
            "g_e_rayleigh_in_Be0": round(float(g_e @ (Be_0 @ g_e)) / float(np.dot(g_e, g_e)), 4),
        }

        rec["etas"] = {}
        for label, eta in etas:
            # Exact-eigenvector even lift with Krylov m=0..3 for D_e^{-1} p_perp
            a_X = -(float(ev_He[0]) + eta)
            c_e = float(ev_He[1] + eta)
            lhs_lift = 2.0 * (b_X ** 2) / a_X
            De_eta = De_0 + eta * np.eye(N - 1)
            exact_De_res = float(np.sum((p_perp_coords ** 2) / (ev_He[1:] + eta)))
            k_De = krylov_residual_ub(De_eta, p_perp_coords, c_e, max_m=3)
            even_lift_k = {
                m: {
                    "RHS_ub": round(1.0 + 2.0 * d["total_ub"], 7),
                    "margin_LHS_minus_RHS_ub": round(lhs_lift - (1.0 + 2.0 * d["total_ub"]), 7),
                    "PASS": bool(lhs_lift >= 1.0 + 2.0 * d["total_ub"]),
                }
                for m, d in k_De.items()
            }

            # Unified Schur even & odd at eta
            Be_eta = Be_0 + eta * np.eye(N - 1)
            k_Be = krylov_residual_ub(Be_eta, g_e, float(ev_Be0[0] + eta), max_m=3)
            alpha_e = alpha0_e + eta
            schur_e = {m: round(d["total_ub"] / alpha_e, 5) for m, d in k_Be.items()}

            Bo_eta = Bo_0 + eta * np.eye(N - 1)
            c_o = float(ev_Ho[0] + eta)
            k_Bo = krylov_residual_ub(Bo_eta, g_o, float(ev_Bo0[0] + eta), max_m=3)
            alpha_o = alpha0_o + eta
            schur_o = {m: round(d["total_ub"] / alpha_o, 5) for m, d in k_Bo.items()}

            # Exact Galerkin-shifted odd trial vector v_o = (s / (D - <g, z_m>)) * (p_hat - z_m)
            # Directly verify in prompt's residual identity: 2 * (2<po, v> - <v, Ao v> + ||r||^2/c_o) <= 1!
            Ao = Ho + eta * np.eye(N)
            D_scal = 2.0 * po_norm2 + alpha_o
            s_norm = math.sqrt(po_norm2)
            galerkin_odd = {}
            cols_o = [g_o]
            for m in (1, 2, 3):
                if m > 1:
                    cols_o.append(Bo_eta @ cols_o[-1])
                Qm, _ = np.linalg.qr(np.column_stack(cols_o))
                cm = solve(Qm.T @ (Bo_eta @ Qm), Qm.T @ g_o)
                zm_coords = Qm @ cm
                gz = float(np.dot(g_o, zm_coords))
                v_trial = (s_norm / (D_scal - gz)) * (po_hat - U_o @ zm_coords)
                r_trial = po - Ao @ v_trial
                main2 = 2.0 * (2.0 * float(np.dot(po, v_trial)) - float(v_trial @ (Ao @ v_trial)))
                res2 = 2.0 * float(np.dot(r_trial, r_trial)) / c_o
                galerkin_odd[f"m={m}"] = {
                    "2_quad_main": round(main2, 6),
                    "2_res_ub": round(res2, 6),
                    "total_ub_le_1": round(main2 + res2, 6),
                    "PASS": bool(main2 + res2 <= 1.0),
                }

            rec["etas"][label] = {
                "eta": round(eta, 6),
                "even_lift_LHS": round(lhs_lift, 7),
                "even_lift_exact_RHS": round(1.0 + 2.0 * exact_De_res, 7),
                "even_lift_krylov": even_lift_k,
                "schur_even_ratio_ub": schur_e,
                "schur_odd_ratio_ub": schur_o,
                "odd_galerkin_direct_id": galerkin_odd,
            }
            print(
                f"X={X:2d} {label:8s} | EvenLift PASS(m=0..3)={[even_lift_k[f'm={k}']['PASS'] for k in range(4)]} "
                f"(m=1 margin={even_lift_k['m=1']['margin_LHS_minus_RHS_ub']:+.5f}) | "
                f"SchurO(1..3)={schur_o['m=1']:.3f}/{schur_o['m=2']:.3f}/{schur_o['m=3']:.3f} | "
                f"SchurE(1..3)={schur_e['m=1']:.3f}/{schur_e['m=2']:.3f}/{schur_e['m=3']:.3f} | "
                f"OddGalDirect(1..3)={galerkin_odd['m=1']['total_ub_le_1']:.4f}/{galerkin_odd['m=2']['total_ub_le_1']:.4f}/{galerkin_odd['m=3']['total_ub_le_1']:.4f}",
                flush=True,
            )
        all_rows.append(rec)

    Path("data/even_lift_and_jump_laplacian.json").write_text(json.dumps(all_rows, indent=2), encoding="utf-8")
    print(f"\nSaved data/even_lift_and_jump_laplacian.json in {time.time()-t0:.1f}s")


if __name__ == "__main__":
    main()
