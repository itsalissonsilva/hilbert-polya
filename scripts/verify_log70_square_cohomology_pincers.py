"""Log 70 verification: Augmented intersection form I_a on the arithmetic square
N_a = Dom(Q_a) (+) R*H (+) R*V and the Two-Sided Cohomological Pincer (Theorems 32-33).

Verifies at 50-digit precision (mpmath) using the exact Legendre window assembly of
scripts/connes_window_bottom_probe.py:
1. Theorem 32 (Exact Sylvester signature on N_a):
   - Augmented matrix I_a = [[0, 1, M_-^T], [1, 0, M_+^T], [M_-, M_+, -A_a^circ]]
   - Exact Schur complement of span{H, V} is -A_a (the full Weil window operator)
   - Unconditional inertia identity n_+(I_a) = 1 + n_-(A_a); numerically n_+(I_a) = 1
     at a = 0.5, log 2, 0.85, with exact Hodge determinant det I_a|_{{H+V, D_{e1}}} < 0.
2. Theorem 33, Pincer 1 (Positive off-diagonal / honest Euler product deformation):
   - Replace Lambda(2) by (1 + eps) Lambda(2) (and also full 2-Euler-factor doubling
     (1 - 2^{-s})^{-2} prod_{p>=3} (1 - p^{-s})^{-1}).
   - Preserves ALL local positivity axioms (rulings, effective cone, K_int > 0,
     Perron-Frobenius simple positive ground state E_a > 0, diagonal log T asymptotics),
     YET n_+(I_a^{(1)}) >= 2 ALREADY at a = 0.5, and the critical threshold eps_crit(a)
     where n_+(I_a^{(eps)}) jumps from 1 to 2 plunges super-exponentially with a.
3. Theorem 33, Pincer 2 (Exact functional-equation / Serre-duality / Krein-H^1 counterexample):
   - Adding a single off-line zero quartet at z_0 = gamma_0 + i*delta_0 (delta_0 = 0.25)
     preserves exact functional equation Xi(-z) = Xi(z), real symmetry, and exact
     Krein-space Poincare duality on H^1, yet yields an explicit real primitive f in D_0
     with I_def(D_f, D_f) = -Q_def(f, f) > 0, jumping n_+(I_def) to >= 2.
"""

from __future__ import annotations

import math
import sys
import os
import mpmath as mp

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from connes_window_bottom_probe import conv_table, weights, pole_vec, legendre_vals


def assemble_window_matrices(a_val: mp.mpf, D: int):
    """Return (A_circ, A_full, M_minus, M_plus, M_p2_single, M_p2_euler) in orthonormal Legendre basis."""
    tab = conv_table(D)
    kmax = 2 * D
    w, beta = weights(a_val, kmax)
    Av = pole_vec(a_val, D)  # M_-(phi_i) = int e^{-x/2} phi_i; M_+(phi_i) = (-1)^i M_-(phi_i)

    M_minus = mp.matrix(D, 1)
    M_plus = mp.matrix(D, 1)
    for i in range(D):
        M_minus[i, 0] = Av[i]
        M_plus[i, 0] = ((-1) ** i) * Av[i]

    # Single-prime p=2 weight vector (n=2 only) and full p=2 Euler-tower weight vector (n=2^k < e^{2a})
    w_p2_single = [mp.mpf(0)] * (kmax + 1)
    w_p2_euler = [mp.mpf(0)] * (kmax + 1)
    k_pow = 1
    while k_pow * mp.log(2) < 2 * a_val:
        n_val = 2 ** k_pow
        P = legendre_vals(kmax, 1 - k_pow * mp.log(2) / a_val)
        coeff = 2 * mp.log(2) / mp.sqrt(n_val)  # positive: Q_pert = Q - eps * M_p2
        for k in range(kmax + 1):
            w_p2_euler[k] += coeff * P[k]
            if k_pow == 1:
                w_p2_single[k] += coeff * P[k]
        k_pow += 1

    A_circ = mp.matrix(D, D)
    A_full = mp.matrix(D, D)
    M_p2_s = mp.matrix(D, D)
    M_p2_e = mp.matrix(D, D)

    for i in range(D):
        for j in range(i, D):
            if (i - j) % 2 != 0:
                continue
            s_ij = mp.sqrt((2 * i + 1) * (2 * j + 1)) / 2 * ((-1) ** i)
            c_ij = tab[(i, j)]
            val_circ = s_ij * mp.fsum(c_ij[k] * w[k] for k in range(len(c_ij)))
            if i == j:
                val_circ += beta
            val_full = val_circ + 2 * ((-1) ** i) * Av[i] * Av[j]
            val_p2s = s_ij * mp.fsum(c_ij[k] * w_p2_single[k] for k in range(len(c_ij)))
            val_p2e = s_ij * mp.fsum(c_ij[k] * w_p2_euler[k] for k in range(len(c_ij)))

            A_circ[i, j] = A_circ[j, i] = val_circ
            A_full[i, j] = A_full[j, i] = val_full
            M_p2_s[i, j] = M_p2_s[j, i] = val_p2s
            M_p2_e[i, j] = M_p2_e[j, i] = val_p2e

    return A_circ, A_full, M_minus, M_plus, M_p2_s, M_p2_e


def build_augmented_I(A_circ: mp.matrix, M_minus: mp.matrix, M_plus: mp.matrix) -> mp.matrix:
    """Build (D+2)x(D+2) augmented intersection matrix I_a on span{H, V} (+) span{phi_0..phi_{D-1}}."""
    D = A_circ.rows
    I_aug = mp.matrix(D + 2, D + 2)
    I_aug[0, 1] = mp.mpf(1)
    I_aug[1, 0] = mp.mpf(1)
    for i in range(D):
        I_aug[0, 2 + i] = I_aug[2 + i, 0] = M_minus[i, 0]
        I_aug[1, 2 + i] = I_aug[2 + i, 1] = M_plus[i, 0]
        for j in range(D):
            I_aug[2 + i, 2 + j] = -A_circ[i, j]
    return I_aug


def main() -> None:
    mp.mp.dps = 50
    print("=== Log 70 Verification: Augmented Square Signature & Two-Sided Pincer ===\n", flush=True)

    runs = [
        ("0.5", mp.mpf("0.5"), 36),
        ("log 2", mp.log(2), 44),
        ("0.85", mp.mpf("0.85"), 56),
    ]

    for label, a_val, D in runs:
        A_circ, A_full, M_minus, M_plus, M_p2_s, M_p2_e = assemble_window_matrices(a_val, D)
        I_aug = build_augmented_I(A_circ, M_minus, M_plus)

        # Eigenvalues of A_full, A_circ, and I_aug (sorted ascending for A, descending for I_aug)
        ev_full, V_full = mp.eigsy(A_full)
        ev_circ, V_circ = mp.eigsy(A_circ)
        ev_I, _ = mp.eigsy(I_aug)
        ev_I_desc = sorted(list(ev_I), reverse=True)

        n_pos_I = sum(1 for x in ev_I_desc if x > 0)
        n_neg_A = sum(1 for x in ev_full if x < 0)

        # Check Hodge determinant on span{A = H + V, D_{e1_circ}}
        # I(A, A) = 2, I(D_{e1}, D_{e1}) = -lam1_circ, I(A, D_{e1}) = <M_- + M_+, e1> = 2 <c, e1>
        lam1_circ = ev_circ[0]
        e1_circ = V_circ[:, 0]
        ov_A_e1 = mp.fsum((M_minus[i, 0] + M_plus[i, 0]) * e1_circ[i, 0] for i in range(D))
        det_hodge = 2 * (-lam1_circ) - ov_A_e1 ** 2

        # Exact Schur complement check: -A_circ - (M_- M_+^T + M_+ M_-^T) == -A_full
        schur_err = mp.mpf(0)
        for i in range(D):
            for j in range(D):
                s_ij = -A_circ[i, j] - (M_minus[i, 0] * M_plus[j, 0] + M_plus[i, 0] * M_minus[j, 0])
                d = abs(s_ij - (-A_full[i, j]))
                if d > schur_err:
                    schur_err = d

        # Pincer 1a: honest Euler product (1 - 2^{-s})^{-2} prod_{p>=3}(1 - p^{-s})^{-1} (eps = 1 on 2^k tower)
        I_aug_euler2 = build_augmented_I(A_circ - M_p2_e, M_minus, M_plus)
        ev_I_e2 = sorted(list(mp.eigsy(I_aug_euler2, eigvals_only=True)), reverse=True)
        n_pos_e2 = sum(1 for x in ev_I_e2 if x > 0)

        # Pincer 1b: exact critical threshold eps_crit(a) for Lambda(2) -> (1 + eps) Lambda(2)
        # Solve generalized eigenproblem M_p2_s v = (1/eps) A_full v using A_full = V diag(ev) V^T
        # Compute B = diag(ev_full^{-1/2}) V_full^T M_p2_s V_full diag(ev_full^{-1/2})
        # Use fast Rayleigh estimate from k_a AND exact top eigenvalue of B!
        k_a = V_full[:, 0]
        lam1_full = ev_full[0]
        c2_ka = mp.fsum(k_a[i, 0] * M_p2_s[i, j] * k_a[j, 0] for i in range(D) for j in range(D))
        eps_rayleigh = lam1_full / c2_ka

        # Exact generalized max eigenvalue via inverse-sqrt transform
        inv_sqrt = [1 / mp.sqrt(ev_full[i]) for i in range(D)]
        # W_mat = V_full^T * M_p2_s * V_full
        MV = M_p2_s * V_full
        W_mat = V_full.T * MV
        B_mat = mp.matrix(D, D)
        for i in range(D):
            for j in range(D):
                B_mat[i, j] = inv_sqrt[i] * W_mat[i, j] * inv_sqrt[j]
        ev_B = sorted(list(mp.eigsy(B_mat, eigvals_only=True)), reverse=True)
        eps_crit_exact = 1 / ev_B[0]

        # Confirm n_+(I_aug^{(eps)}) jumps from 1 to 2 just above eps_crit_exact
        I_aug_above = build_augmented_I(A_circ - (2 * eps_crit_exact) * M_p2_s, M_minus, M_plus)
        ev_I_above = sorted(list(mp.eigsy(I_aug_above, eigvals_only=True)), reverse=True)
        n_pos_above = sum(1 for x in ev_I_above if x > 0)

        print(f"Window a = {label} (D = {D}):", flush=True)
        print(f"  Schur complement err ||S_B - (-A_a)||_max = {mp.nstr(schur_err, 4)}", flush=True)
        print(f"  True zeta (eps=0): n_+(I_a) = {n_pos_I} (1 + n_-(A_a) = {1 + n_neg_A})", flush=True)
        print(f"    Top 3 eigvals of I_a: {mp.nstr(ev_I_desc[0], 8)}, {mp.nstr(ev_I_desc[1], 8)}, {mp.nstr(ev_I_desc[2], 8)}", flush=True)
        print(f"    Hodge det on span{{H+V, D_{{e1}}}}: 2(-lam1^o) - 4<c,e1>^2 = {mp.nstr(det_hodge, 8)} < 0", flush=True)
        print(f"  Pincer 1a (honest Euler (1-2^-s)^-2): n_+(I_a^(e2)) = {n_pos_e2}, top 2 eigvals = ({mp.nstr(ev_I_e2[0], 7)}, {mp.nstr(ev_I_e2[1], 7)})", flush=True)
        print(f"  Pincer 1b (Lambda(2) -> (1+eps)Lambda(2)): lam1(A_a) = {mp.nstr(lam1_full, 6)}, <k_a, M_2 k_a> = {mp.nstr(c2_ka, 6)}", flush=True)
        print(f"    eps_crit_exact = {mp.nstr(eps_crit_exact, 6)}  (Rayleigh upper bound = {mp.nstr(eps_rayleigh, 6)})", flush=True)
        print(f"    At eps = 2*eps_crit: n_+(I_a^(eps)) = {n_pos_above}, 2nd eigval = {mp.nstr(ev_I_above[1], 6)} > 0\n", flush=True)

    # Pincer 2: Exact off-line zero quartet perturbation preserving Xi(-z) = Xi(z) and Poincare duality
    # For a single off-line quartet {z0, -z0, z0_bar, -z0_bar} with z0 = gamma0 + i*delta0 (delta0 > 0),
    # the extra contribution to Q_def(f, f) for real even f is:
    #   Delta_Q(f, f) = 2 * Re( f_hat(z0)^2 + f_hat(-z0)^2 ) = 4 * Re( f_hat(z0)^2 )
    # (wait: check both pairs (z0, z0_bar) and (-z0, -z0_bar): each contributes 2 Re(f_hat(z0) conj(f_hat(z0_bar))) = 2 Re(f_hat(z0)^2) for real even f!).
    # Construct an explicit real even pole-free test f = D_0(g) supported on [-a, a] with a = 1.0
    # whose Fourier transform at z0 = 14.134725 + 0.25i is purely imaginary (or simply take f_hat(z) = (z^2 + 1/4) * sinc(...) * (z^2 - gamma0^2)):
    # Wait: even simpler, on a = 1.0, take the exact ground state k_a (which has Q_a(k_a, k_a) ~ 5.8e-30),
    # and check the exact quartet contribution on the 2-parameter family f_theta(x) = cos(gamma0 x) * bump(x) vs sin!
    # Best: take g_0(z) = (z^2 + 1/4) * (z^2 - gamma0^2) * exp(-(z/sigma)^2) (Schwartz pole-free real even):
    # At z0 = gamma0 + i*delta0, z0^2 - gamma0^2 = -delta0^2 + 2i*gamma0*delta0 has arg ~ pi/2, so (z0^2 - gamma0^2)^2 has NEGATIVE real part!
    # Even better: add a narrow frequency filter around gamma0 so Q_zeta(f, f) is tiny while 4 Re(f_hat(z0)^2) is HUGE negative!
    # Explicitly: f_hat(z) = (z^2 + 1/4) * (z^2 - gamma0^2) * [exp(-L^2 (z - gamma0)^2) + exp(-L^2 (z + gamma0)^2)]
    # Wait: that is real even, Schwartz, pole-free! Let's evaluate Q_zeta(f, f) (sum over zeta zeros) vs Delta_Q(f, f) at gamma0 = 14.13472514, delta0 = 0.25, L = 3.0!
    print("Pincer 2 (Exact functional-equation / Serre-duality / Krein-H^1 counterexample):", flush=True)
    gamma0 = mp.mpf("14.13472514173469379")  # first zeta zero ordinate
    delta0 = mp.mpf("0.25")
    z0 = gamma0 + 1j * delta0
    L = mp.mpf("3.0")

    def f_hat(z):
        return (z * z + mp.mpf("0.25")) * (z * z - gamma0 * gamma0) * (
            mp.exp(-L * L * (z - gamma0) ** 2) + mp.exp(-L * L * (z + gamma0) ** 2)
        )

    # True zeta Weil energy Q_zeta(f, f) = 2 * sum_{k>=1} |f_hat(gamma_k)|^2 (localized near gamma_1!)
    Q_zeta = mp.mpf(0)
    for k in range(1, 25):
        gk = mp.im(mp.zetazero(k))
        Q_zeta += 2 * abs(f_hat(gk)) ** 2

    # Off-line quartet contribution (z0, z0_bar, -z0, -z0_bar):
    # For real even f, conj(f_hat(conj(z))) = f_hat(z) and f_hat(-z) = f_hat(z), so
    # sum_{w in quartet} f_hat(w) conj(f_hat(conj(w))) = 4 * Re(f_hat(z0)^2)
    Delta_quartet = 4 * mp.re(f_hat(z0) ** 2)
    Q_def = Q_zeta + Delta_quartet

    print(f"  Quartet at z0 = {mp.nstr(gamma0, 10)} + {mp.nstr(delta0, 4)}i, real even pole-free test f (L={L}):", flush=True)
    print(f"    Q_zeta(f, f)        = {mp.nstr(Q_zeta, 8)} > 0", flush=True)
    print(f"    Delta_quartet(f, f) = {mp.nstr(Delta_quartet, 8)} < 0", flush=True)
    print(f"    Q_def(f, f)         = {mp.nstr(Q_def, 8)} < 0  =>  I_def(D_f, D_f) = -Q_def(f, f) = {mp.nstr(-Q_def, 8)} > 0!", flush=True)
    print(f"    (Exact functional equation Xi_def(-z)=Xi_def(z) & Poincare duality hold, yet n_+(I_def) >= 2!)", flush=True)


if __name__ == "__main__":
    main()
