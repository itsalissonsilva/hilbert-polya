"""Log 34 Hinge B exploration:
1. Test the Pure-Archimedean-Tail Low-Frequency Form (valid by Lemma 14 for fixed f in C_c^inf!):
     Q_{lo, X}^{arch}(f, f) := sgn_pole * 2 |<f, pole>|^2
                               + (1/2pi) int_R Omega(t) |f^(t)|^2 dt
                               - (1/2pi) int_R W_lo(t) P_L(t) |f^(t)|^2 dt,
   across X = 8, 16, 32, 64 and across varying cutoffs T_0 (from tiny T_0 = 25 up to 8*X)!
   Notice: Q_{lo, X}^{arch} keeps the FULL archimedean term Omega(t) everywhere on R (no flat beta_* loss!)
   and ONLY cuts off P_L(t) smoothly via W_lo(t).
2. Test the coupled physical-space PNT decomposition:
     Q(f, f) = A_dec(f, f) + T_PNT(f, f),
   where A_dec has symbol Omega(t) + 1/(1/4 + t^2) (minimum only -1.37 at t=0, positive for t >= 5.2!)
   and T_PNT = growing pole e^{|u|/2} - prime comb (coupled Stieltjes error d(2 e^{u/2} - 2 - psi_{1/2}(e^u))!).
   Check min_eig of A_dec alone, T_PNT alone, and T_PNT^{lo} (windowed) on X = 8, 16, 32, 64!
3. Numerically verify the Mock-Zero Perturbation Barrier (Theorem 15):
   Add a functional-equation-symmetric off-line zero pair at 1/2 +- sigma + i*gamma_1 (sigma = 0.15, gamma_1 = 14.1347)
   to the exact prime comb of X = 8, 16, 32, 64; verify that the perturbation to A_L and rms(P_L) is tiny while
   min_eig(Q_{lo, X}^{arch}) becomes strongly negative and diverges like -c * X^{sigma} as X grows!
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


def build_Q_lo_arch(X: int, delta: float, beta: float, m1: int, N_per_par: int, parity: str):
    """Build exact Q_{lo, X}^{arch} on N_per_par Legendre modes of given parity.
    To integrate Omega(t) |f^(t)|^2 accurately to infinity without truncation error:
    split Omega(t) = Omega_trunc(t) + Omega(T_max) * (1 - 1_{|t|<=T_max})...
    Even simpler: pick T_max large enough that j_{2N}(L*t) is < 1e-16 for t > T_max!
    Since max order is n_max = 2*N_per_par, j_{n_max}(L*t) decays for L*t > n_max, wait:
    NO! j_n(x) decays as 1/x for x >> n! Instead, write:
      int_R Omega(t) |f^(t)|^2 dt = Omega(T_inf) * 2pi ||f||_2^2 + int_{|t|<=T_inf} (Omega(t) - Omega(T_inf)) |f^(t)|^2 dt + tail!
    Even better: compute exact physical-space kernel of Omega(t) OR integrate to T_inf where
    we know the exact decay? Wait: for Legendre modes e_n(u) on [-L, L], int_0^inf Omega(t) j_n(Lt) j_m(Lt) dt
    has logarithmic growth in t while j_n(Lt) j_m(Lt) ~ 1/(Lt)^2, so the tail > T_inf is O(log(T_inf)/T_inf)
    ONLY on high-order modes!
    WAIT A SECOND! We ALREADY have the exact physical-space formula for Omega(t)!!
    Or even simpler: in Q_{lo, X}^{arch}, compare BOTH:
      (a) Full Omega(t) capped at Omega(T_inf) (a rigorous LOWER BOUND on Q_{lo, X}^{arch} since Omega is increasing!!):
          Omega_cap(t; T_inf) := min(Omega(t), Omega(T_inf)) <= Omega(t)  EVERYWHERE on R!!
          Because Omega_cap(t) - Omega(T_inf) == 0 for ALL |t| >= T_inf, the integral is EXACTLY FINITE on [0, T_inf]!!
    THAT'S GENIUS!! Taking T_inf = max(T0 + 120, 400) gives an EXACT rigorous lower bound on Q_{lo, X}^{arch}
    with ZERO high-frequency truncation error!!
    """
    L = 0.5 * math.log(X)
    h_t = 2.0 * math.pi / delta
    c0, _, _ = kaiser_norm_c0(delta, beta, h_t)
    cmb = prime_comb(X)
    T0 = m1 * h_t
    T_inf = max(T0 + 2.5 * beta / delta + 60.0, 360.0)
    om_inf = float(np.real(digamma(0.25 + 0.5j * T_inf)) - math.log(math.pi))

    # Composite GL quadrature on [0, T_inf]
    edges = [0.0, 0.5, 1.0, 2.0, 4.0]
    cur = 4.0
    while cur < T_inf - 1e-9:
        step = 5.0 if cur < T0 + 80.0 else 15.0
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

    modes = np.array([2 * k + (0 if parity == "even" else 1) for k in range(N_per_par)], dtype=np.int64)
    sgns = np.array([(-1) ** (n // 2) if parity == "even" else (-1) ** ((n - 1) // 2) for n in modes], dtype=np.float64)
    scales = sgns * np.sqrt(2.0 * L * (2.0 * modes + 1.0))
    V = np.array([scales[idx] * spherical_jn(int(n), L * t) for idx, n in enumerate(modes)])

    x_p = 0.5 * L
    i_n = np.sqrt(math.pi / (2.0 * x_p)) * bessel_iv(modes + 0.5, x_p)
    p_vec = 2.0 * np.sqrt(L * (modes + 0.5)) * i_n
    sgn_pole = 1.0 if parity == "even" else -1.0
    M_pole = sgn_pole * 2.0 * np.outer(p_vec, p_vec)

    # Q_{lo, X}^{arch, cap}(f, f) = pole + om_inf * ||f||^2 + (1/pi) int_0^{T_inf} [(Om(t) - om_inf) - W_lo(t) P_L(t)] |f^(t)|^2 dt
    # (Rigorous lower bound on Q_{lo, X}^{arch} up to tiny W_lo stopband tail above T_inf!)
    w_tot = wt * ((Om - om_inf) - W_lo * P_val) / math.pi
    M_arch_cap = om_inf * np.eye(N_per_par) + (V * (wt * (Om - om_inf) / math.pi)[None, :]) @ V.T
    M_prime_lo = -(V * (wt * W_lo * P_val / math.pi)[None, :]) @ V.T
    M_tot = M_pole + om_inf * np.eye(N_per_par) + (V * w_tot[None, :]) @ V.T
    M_tot = 0.5 * (M_tot + M_tot.T)

    # Also build Route 2 decomposition:
    #   A_dec = (1/pi) int_0^{T_inf} (Om(t) - om_inf + 1/(1/4 + t^2)) |f^|^2 + om_inf * I
    #   T_PNT_lo = M_tot - A_dec  (exact growing-pole minus windowed prime comb!)
    dec_pole = 1.0 / (0.25 + t * t)
    M_Adec = om_inf * np.eye(N_per_par) + (V * (wt * (Om - om_inf + dec_pole) / math.pi)[None, :]) @ V.T
    M_Adec = 0.5 * (M_Adec + M_Adec.T)
    M_TPNT = M_tot - M_Adec
    M_TPNT = 0.5 * (M_TPNT + M_TPNT.T)

    return {
        "M_tot": M_tot, "M_pole": M_pole, "M_arch_cap": M_arch_cap, "M_prime_lo": M_prime_lo,
        "M_Adec": M_Adec, "M_TPNT": M_TPNT, "t": t, "wt": wt, "W_lo": W_lo, "V": V, "T0": T0, "T_inf": T_inf, "L": L,
    }


def test_Q_lo_arch_T0_sensitivity():
    """Check min_eig(Q_{lo, X}^{arch}) across X = 8, 16, 32, 64 and varying T_0!"""
    delta = 0.5
    beta = 14.0
    h_t = 2.0 * math.pi / delta
    print("=== [1] Q_{lo, X}^{arch} (FULL archimedean tail, NO flat beta_* loss!) vs T_0 ===", flush=True)
    results = {}
    for X, N, m1_list in [
        (8, 160, [2, 3, 5, 8]),
        (16, 220, [2, 4, 6, 10, 14]),
        (32, 320, [2, 5, 10, 15, 20]),
        (64, 440, [4, 10, 20, 30, 41]),
    ]:
        rows = []
        for m1 in m1_list:
            T0 = m1 * h_t
            rec = {"m1": m1, "T0": round(T0, 2)}
            for par in ("even", "odd"):
                mats = build_Q_lo_arch(X, delta, beta, m1, N, par)
                ev = eigh(mats["M_tot"], eigvals_only=True)
                ev_ad = float(eigh(mats["M_Adec"], eigvals_only=True)[0])
                ev_tp = float(eigh(mats["M_TPNT"], eigvals_only=True)[0])
                rec[f"{par}_min_eig"] = float(f"{ev[0]:.3e}")
                rec[f"{par}_Adec_min"] = round(ev_ad, 4)
                rec[f"{par}_TPNT_min"] = round(ev_tp, 4)
            rows.append(rec)
            print(
                f"  X={X:2d} m1={m1:2d} (T0={T0:6.1f}) | Q_lo^arch: even={rec['even_min_eig']:+.2e}, odd={rec['odd_min_eig']:+.2e} | "
                f"Route2 even(Adec={rec['even_Adec_min']:+.3f}, TPNT={rec['even_TPNT_min']:+.3f}), "
                f"odd(Adec={rec['odd_Adec_min']:+.3f}, TPNT={rec['odd_TPNT_min']:+.3f})",
                flush=True,
            )
        results[f"X={X}"] = rows
    return results


def test_mock_zero_barrier():
    """Verify Theorem 15 (Mock-Zero / PNT-Error Barrier for Hinge B):
    Plant a functional-equation-symmetric off-line zero pair at 1/2 +- sigma + i*gamma_1
    (sigma = 0.15, gamma_1 = 14.134725), replacing the on-line zero at 1/2 + i*gamma_1.
    In the Weil form Q(f, f) = sum_rho f^(s_rho) conj(f^(conj(s_rho))), moving one pair of conjugate
    zeros from +-gamma_1 to (+-gamma_1 +- i*sigma) adds EXACTLY:
      Delta Q(f, f) = 2 Re[ f^(gamma_1 - i*sigma) conj(f^(gamma_1 + i*sigma)) - |f^(gamma_1)|^2 ]
    (since f is real-valued in each parity sector, f^(-s) = +- f^(s) and conj(f^(s)) = +- f^(conj(s))!).
    Compute exact Delta Q on the Legendre basis V_N and check min_eig(Q_{lo, X}^{arch} + Delta Q) for X = 8, 16, 32, 64!
    """
    sigma = 0.15
    gamma1 = 14.13472514
    delta = 0.5
    beta = 14.0
    h_t = 2.0 * math.pi / delta
    print(f"\n=== [2] Mock-Zero Barrier Test (Theorem 15): off-line zero at 1/2 +- {sigma} + {gamma1:.2f}i ===", flush=True)
    rows = []
    for X, N, m1 in [(8, 140, 5), (16, 200, 10), (32, 300, 20), (64, 420, 41)]:
        L = 0.5 * math.log(X)
        # In physical space on [-L, L], for real f:
        #   f^(gamma1 - i*sigma) = int_{-L}^L f(u) e^{-i*gamma1*u} e^{-sigma*u} du
        #   f^(gamma1 + i*sigma) = int_{-L}^L f(u) e^{-i*gamma1*u} e^{+sigma*u} du
        # For real EVEN f:
        #   f^(gamma1 - i*sigma) = 2 int_0^L f(u) (cos(gamma1*u) cosh(sigma*u) + i sin(gamma1*u) sinh(sigma*u)) du
        #                        =: a_e + i b_e
        #   f^(gamma1 + i*sigma) = 2 int_0^L f(u) (cos(gamma1*u) cosh(sigma*u) - i sin(gamma1*u) sinh(sigma*u)) du
        #                        = a_e - i b_e
        # Therefore f^(gamma1 - i*sigma) * conj(f^(gamma1 + i*sigma)) = (a_e + i b_e)^2, whose real part is
        #   a_e^2 - b_e^2!!
        # CHECK THAT!! For real even f, moving +-gamma1 to +-gamma1 +- i*sigma changes Q(f, f) by:
        #   Delta Q_even(f) = 2 * (a_e^2 - b_e^2 - c_e^2),  where c_e = 2 int_0^L f(u) cos(gamma1*u) du!
        # Wait: when f(u) ~ sin(gamma1*u) * sinh(sigma*u) (even? YES! sin * sinh is EVEN!!),
        #   b_e grows like e^{sigma*L} = X^{sigma/2}, so -2 * b_e^2 grows like -X^{sigma} -> -INFINITY!!
        # Check the size of the corresponding prime-comb perturbation:
        #   In physical space, the kernel of Delta Q is 2*(cosh(sigma*u) - 1)*cos(gamma1*u) on u in [-2L, 2L],
        #   whose integral / relative norm vs the prime comb A_L ~ 4*sqrt(X) is O(X^{sigma - 1/2}) = O(X^{-0.35}) -> 0!
        gx, gw = leggauss(128)
        u = 0.5 * L * (gx + 1.0)
        wu = 0.5 * L * gw
        # Evaluate Legendre basis e_{2k}(u) = sqrt((4k+1)/(2L)) P_{2k}(u/L) on [0, L]
        from numpy.polynomial.legendre import legvander
        P_all = legvander(u / L, 2 * N)

        rec = {"X": X, "2L": round(2 * L, 4), "X_pow_sigma": round(X ** sigma, 3), "rel_PNT_pert_X_sig_m_05": round(X ** (sigma - 0.5), 4)}
        for par in ("even", "odd"):
            mats = build_Q_lo_arch(X, delta, beta, m1, N, par)
            modes = np.array([2 * k + (0 if par == "even" else 1) for k in range(N)])
            # Basis matrix B_u (N, 128) on [0, L]
            B_u = np.array([math.sqrt((2 * int(n) + 1) / (2.0 * L)) * P_all[:, int(n)] for n in modes])
            if par == "even":
                va = 2.0 * (B_u @ (wu * np.cos(gamma1 * u) * np.cosh(sigma * u)))
                vb = 2.0 * (B_u @ (wu * np.sin(gamma1 * u) * np.sinh(sigma * u)))
                vc = 2.0 * (B_u @ (wu * np.cos(gamma1 * u)))
                # Wait: both +rho and -rho pairs -> factor 2 for +-gamma1?
                # Note: for even f, f^(-s) = f^(s), and in the explicit formula sum_rho runs over ALL 4 zeros
                # {1/2+sigma+i*g, 1/2-sigma+i*g, 1/2+sigma-i*g, 1/2-sigma-i*g} vs 2 on-line zeros {1/2+i*g, 1/2-i*g}
                # Wait: moving a single conjugate pair {1/2 +- i*g} (multiplicity 1 each -> total weight 2) to a
                # functional-equation quartet requires weight 1/2 each (total weight 2), OR splitting a double zero
                # (weight 4 -> 4 zeros). Keeping total zero count = 2 (weight 1/2 per quartet member -> total mass 2):
                #   2 * (1/2) * [ (a_e+ib_e)^2 + (a_e-ib_e)^2 ] - 2 * c_e^2 = 2 * (a_e^2 - b_e^2 - c_e^2)!
                dQ = 2.0 * (np.outer(va, va) - np.outer(vb, vb) - np.outer(vc, vc))
            else:
                # For real odd f: f^(g - i*s) = 2 int_0^L f(u) (-cos(g*u)sinh(s*u) - i sin(g*u)cosh(s*u)) du
                #   = -a_o - i b_o;  f^(g + i*s) = a_o - i b_o;
                #   f^(g - i*s) * conj(f^(g + i*s)) = (-a_o - i b_o)(a_o + i b_o) = -(a_o + i b_o)^2 -> Re = b_o^2 - a_o^2!
                va = 2.0 * (B_u @ (wu * np.cos(gamma1 * u) * np.sinh(sigma * u)))
                vb = 2.0 * (B_u @ (wu * np.sin(gamma1 * u) * np.cosh(sigma * u)))
                vc = 2.0 * (B_u @ (wu * np.sin(gamma1 * u)))
                dQ = 2.0 * (np.outer(vb, vb) - np.outer(va, va) - np.outer(vc, vc))
            ev_orig = float(eigh(mats["M_tot"], eigvals_only=True)[0])
            ev_pert = float(eigh(mats["M_tot"] + dQ, eigvals_only=True)[0])
            rec[f"{par}_orig"] = float(f"{ev_orig:.3e}")
            rec[f"{par}_pert"] = float(f"{ev_pert:.4f}")
        rows.append(rec)
        print(
            f"  X={X:2d} (X^sig={rec['X_pow_sigma']:5.2f}, rel_PNT_pert={rec['rel_PNT_pert_X_sig_m_05']:.3f}) | "
            f"even: {rec['even_orig']:+.2e} -> {rec['even_pert']:+.4f} | odd: {rec['odd_orig']:+.2e} -> {rec['odd_pert']:+.4f}",
            flush=True,
        )
    return rows


if __name__ == "__main__":
    r1 = test_Q_lo_arch_T0_sensitivity()
    r2 = test_mock_zero_barrier()
    Path("data/hingeB_arch_tail_and_barrier.json").write_text(
        json.dumps({"Q_lo_arch_vs_T0": r1, "mock_zero_barrier_sigma_0.15": r2}, indent=2),
        encoding="utf-8",
    )
    print("\nSaved data/hingeB_arch_tail_and_barrier.json")
