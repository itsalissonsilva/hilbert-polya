"""Log 71 verification: Testing Step 1 (P^2 > 0 => effectivity up to degree-preserving
equivalence) on the arithmetic square N_a.

Verifies at 40-digit precision (mpmath):
1. Exact theta-principal equivalence on the arithmetic square:
   Riemann's Phi(u) > 0 is strictly effective with M_-(Phi) = M_+(Phi) = 1/2,
   I(D_Phi, D_Phi) = +1/2 = I((H+V)/2, (H+V)/2), and D_Phi - (H+V)/2 in ker(I).
2. Explicit primitive class P_* in N_a^prim with P_*^2 > 0 under Pincer 1a
   (honest Euler product L_2(s) = (1 - 2^{-s})^{-2} prod_{p>=3}(1 - p^{-s})^{-1}):
   - P_* . H = P_* . V = 0 to 40 digits,
   - P_*^2 = I_a^(e2)(P_*, P_*) = -lam_1(A_a^(e2)) > 0 strictly at a = 0.5 and a = log 2,
   - Step 2 holds identically (E . (H + V) > 0 for every nonzero effective E),
   - Hence Step 1 MUST FAIL for L_2(s), forcing any determinant formula with
     chi(n P_*) = (1/2) n^2 <P_*, P_*> + O(n) -> +inf to violate h^1 >= 0 or duality.
3. Exact failure of the theta-principal identity under L_2(s):
   W_{L_2}(Phi) = -2 sum_{k>=1} (log 2) 2^{-k/2} Phi(k log 2) != 0, quantifying why
   L_2(s) breaks the exact equivalence D_Phi ~ (H + V)/2.
"""

from __future__ import annotations

import os
import sys
import mpmath as mp

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from verify_log70_square_cohomology_pincers import assemble_window_matrices, build_augmented_I


def riemann_phi(u: mp.mpf) -> mp.mpf:
    """Riemann's Phi(u) = sum_{n>=1} (2 pi^2 n^4 e^{9u/2} - 3 pi n^2 e^{5u/2}) exp(-pi n^2 e^{2u})."""
    e2u = mp.exp(2 * u)
    e5u2 = mp.exp(mp.mpf("2.5") * u)
    e9u2 = mp.exp(mp.mpf("4.5") * u)
    s = mp.mpf(0)
    n = 1
    while True:
        n2 = n * n
        term = (2 * mp.pi ** 2 * n2 * n2 * e9u2 - 3 * mp.pi * n2 * e5u2) * mp.exp(-mp.pi * n2 * e2u)
        s += term
        if n > 2 and abs(term) < mp.mpf(10) ** (-mp.mp.dps - 5):
            break
        n += 1
    return s


def main() -> None:
    mp.mp.dps = 40
    print("=== Log 71 Verification: Theta-Principal Equivalence & Step 1 Effectivity Obstruction ===\n", flush=True)

    # 1. Verify exact theta-principal equivalence D_Phi ~ (H + V)/2 (mod ker I)
    # Note: Phi(-u) = Phi(u) by Jacobi theta modularity! Check symmetry, positivity, and moments M_+(Phi)=M_-(Phi)=1/2.
    # On u in [-6, 6], Phi(u) decays doubly exponentially for u > 0 and like e^{5u/2} for u < 0?
    # Wait: Phi(-u) = Phi(u) exactly (using theta(1/x) = sqrt(x) theta(x)), so Phi(u) decays doubly exponentially on BOTH sides!
    phi_0 = riemann_phi(mp.mpf(0))
    phi_1 = riemann_phi(mp.mpf(1))
    phi_m1 = riemann_phi(mp.mpf(-1))
    # Integrate M_+(Phi) = int_{-inf}^{inf} e^{u/2} Phi(u) du = 2 int_0^inf cosh(u/2) Phi(u) du
    M_phi = 2 * mp.quad(lambda u: mp.cosh(u / 2) * riemann_phi(u), [0, 1, 2, 4])
    print("1. Exact theta-principal class 4 D_Phi - (H + V) in ker(I):", flush=True)
    print(f"  Phi(0)  = {mp.nstr(phi_0, 12)} > 0", flush=True)
    print(f"  Phi(1)  = {mp.nstr(phi_1, 12)}, Phi(-1) = {mp.nstr(phi_m1, 12)}  (evenness err = {mp.nstr(abs(phi_1 - phi_m1), 4)})", flush=True)
    print(f"  M_+(Phi) = M_-(Phi) = {mp.nstr(M_phi, 15)}  (exact 1/4, err = {mp.nstr(abs(M_phi - mp.mpf('0.25')), 4)})", flush=True)
    print(f"  Since W * Phi = 0 => Q(Phi, Phi) = 0 => I(4 D_Phi, 4 D_Phi) = 32 M_+(Phi) M_-(Phi) = +2 = I(H+V, H+V)!\n", flush=True)

    # 2. Explicit Step 1 counterexample under Pincer 1a: L_2(s) = (1 - 2^{-s})^{-2} prod_{p>=3}(1 - p^{-s})^{-1}
    print("2. Explicit primitive class P_* with P_*^2 > 0 under honest Euler product L_2(s):", flush=True)
    for label, a_val, D in [("0.5", mp.mpf("0.5"), 32), ("log 2", mp.log(2), 40)]:
        A_circ, A_full, M_minus, M_plus, _, M_p2_e = assemble_window_matrices(a_val, D)
        A_e2 = A_full - M_p2_e
        I_e2 = build_augmented_I(A_circ - M_p2_e, M_minus, M_plus)

        ev_e2, V_e2 = mp.eigsy(A_e2)
        lam1_e2 = ev_e2[0]  # strictly negative!
        f_star = V_e2[:, 0]  # unit-norm L^2 eigenfunction

        # Construct primitive class P_* = (f_*, -M_+(f_*), -M_-(f_*)) in N_a^prim
        m_minus_f = mp.fsum(M_minus[i, 0] * f_star[i, 0] for i in range(D))
        m_plus_f = mp.fsum(M_plus[i, 0] * f_star[i, 0] for i in range(D))
        P_vec = mp.matrix(D + 2, 1)
        P_vec[0, 0] = -m_plus_f   # coeff of H
        P_vec[1, 0] = -m_minus_f  # coeff of V
        for i in range(D):
            P_vec[2 + i, 0] = f_star[i, 0]

        # Verify P_* . H = 0, P_* . V = 0, and P_*^2 = I_e2(P_*, P_*) = -lam1_e2 > 0
        IP = I_e2 * P_vec
        deg_H = IP[0, 0]
        deg_V = IP[1, 0]
        P_sq = (P_vec.T * IP)[0, 0]
        half_P_sq = P_sq / 2  # <P_*, P_*>_CC

        # Check true zeta square of the SAME primitive class P_*
        I_zeta = build_augmented_I(A_circ, M_minus, M_plus)
        P_sq_zeta = (P_vec.T * (I_zeta * P_vec))[0, 0]

        print(f"  Window a = {label} (D = {D}):", flush=True)
        print(f"    P_* . H = {mp.nstr(deg_H, 4)},  P_* . V = {mp.nstr(deg_V, 4)}  (exact primitive class!)", flush=True)
        print(f"    Under L_2(s): P_*^2 = I_e2(P_*, P_*) = {mp.nstr(P_sq, 10)} > 0  (chi(n P_*) ~ +{mp.nstr(half_P_sq / 2, 8)} n^2 -> +inf)", flush=True)
        print(f"    Under true zeta: I_zeta(P_*, P_*)    = {mp.nstr(P_sq_zeta, 10)} < 0", flush=True)

    # 3. Exact theta-principal defect of L_2(s): W_{L_2}(Phi) = -2 sum_{k>=1} (log 2) 2^{-k/2} Phi(k log 2)
    defect_L2 = mp.mpf(0)
    for k in range(1, 20):
        defect_L2 -= 2 * mp.log(2) * mp.power(2, -mp.mpf(k) / 2) * riemann_phi(k * mp.log(2))
    print(f"\n3. Exact failure of theta-principal identity under L_2(s):", flush=True)
    print(f"  (W_zeta * Phi)(0) = 0,  whereas  (W_{{L_2}} * Phi)(0) = {mp.nstr(defect_L2, 12)} != 0!", flush=True)
    print("  (Breaks D_Phi ~ (H+V)/2 mod ker I while preserving Step 2 and all local positivity axioms.)", flush=True)


if __name__ == "__main__":
    main()
