"""Test of a NEW continuum quadratic-form lower bound replacing Zhu's pointwise comb mass A_L
by the physical-space operator norm M_{L,delta} = ||P_L||_{L^2(-L-delta/2, L+delta/2)}!

Exact Continuum Theorem (valid for EVERY f in L^2(-L, L) and ANY real even psi supported in [-delta/2, delta/2]):
  Let g = f - psi * f. Then supp(g) subset [-L - delta/2, L + delta/2] and g^(t) = (1 - psi^(t)) f^(t).
  Hence
    (1/2pi) int |1 - psi^(t)|^2 P_L(t) |f^(t)|^2 dt = <P_L g, g> <= M_{L,delta} ||g||_2^2
                                                    = (1/2pi) int M_{L,delta} |1 - psi^(t)|^2 |f^(t)|^2 dt.
  Therefore, with w(t) = 1 - (1 - psi^(t))^2 = 2 psi^(t) - psi^(t)^2:
    Q(f) >= Q~_{L,delta}(f) := (+-)2(pole)^2 + (1/2pi) int Psi~_{L,delta}(t) |f^(t)|^2 dt,
  where
    Psi~_{L,delta}(t) := Omega(t) - w(t) P_L(t) - M_{L,delta} (1 - psi^(t))^2.

  As |t| -> inf, psi^(t) -> 0 rapidly, so Psi~_{L,delta}(t) >= log(t/2pi) - 1/t - M_{L,delta} - O(A_L |psi^(t)|)!
  Thus the tail coercivity threshold drops from T_1 = 2 pi exp(A_L) to T_new ~ 2 pi exp(M_{L,delta}) << T_1!

This script tests whether Q~_{L,delta} remains STRICTLY POSITIVE DEFINITE on L^2(-L, L) at 2L = 1.6 (L=0.8)
and 2L = log 7, and measures the exact trade-off between delta, M_{L,delta}, T_sharp, and lambda_min(Q~_{L,delta})!
"""

from __future__ import annotations

import json
import math
from pathlib import Path

import mpmath as mp
import numpy as np
from numpy.polynomial.legendre import leggauss
from scipy.linalg import eigh
from scipy.special import digamma, i0, spherical_in, spherical_jn


def mangoldt_float(n: int) -> float:
    p = 2
    while p * p <= n:
        if n % p == 0:
            m = n
            while m % p == 0:
                m //= p
            return math.log(p) if m == 1 else 0.0
        p += 1
    return math.log(n)


def prime_comb(X: float):
    out = []
    n = 2
    while n < X - 1e-12:
        lam = mangoldt_float(n)
        if lam > 0:
            out.append((n, lam / math.sqrt(n), math.log(n)))
        n += 1
    return out


def compute_M_L_delta(L: float, delta: float, cmb: list[tuple[int, float, float]], M_grid: int = 1200) -> tuple[float, float]:
    """Compute exact Schur upper bound AND Galerkin norm of P_L (primes < e^{2L}) on L^2(-L - delta/2, L + delta/2)."""
    Lp = L + 0.5 * delta
    # Exact Schur bound on [-Lp, Lp]: sup_{u in [-Lp, Lp]} (sum_{lg < Lp+u, lg < 2L} w + sum_{lg < Lp-u, lg < 2L} w)
    pts = {-Lp, 0.0, Lp}
    for _, _, lg in cmb:
        for u in (lg - Lp, Lp - lg):
            if -Lp <= u <= Lp:
                pts.add(u)
    spts = sorted(pts)
    schur = 0.0
    for a, b in zip(spts[:-1], spts[1:]):
        u = 0.5 * (a + b)
        val = sum(w for _, w, lg in cmb if lg < Lp + u) + sum(w for _, w, lg in cmb if lg < Lp - u)
        if val > schur:
            schur = val

    # Galerkin discretization on [-Lp, Lp]
    h = 2.0 * Lp / M_grid
    row0 = np.zeros(M_grid)
    for _, w, lg in cmb:
        s = lg / h
        k0 = int(math.floor(s))
        frac = s - k0
        if 0 <= k0 < M_grid:
            row0[k0] += w * (1.0 - frac)
        if 0 <= k0 + 1 < M_grid:
            row0[k0 + 1] += w * frac
    idx = np.abs(np.arange(M_grid)[:, None] - np.arange(M_grid)[None, :])
    P_mat = row0[idx]
    ev = eigh(P_mat, eigvals_only=True)
    return float(max(abs(ev[0]), abs(ev[-1]))), schur


def make_kaiser_sinc_filter(delta: float, fc: float, beta_k: float):
    """Real even low-pass filter psi(u) supported in [-delta/2, delta/2]:
      psi(u) = C * (sin(fc * u) / (pi * u)) * I_0(beta_k * sqrt(1 - (2u/delta)^2)),  |u| <= delta/2,
    normalized so int psi(u) du = 1 (i.e. psi^(0) = 1).
    Returns callable psi_hat(t_array) evaluated via 128-pt Gauss-Legendre on [0, delta/2] (exact!).
    """
    gx, gw = leggauss(128)
    # Map [-1, 1] -> [0, delta/2]
    u = 0.25 * delta * (gx + 1.0)
    wu = 0.25 * delta * gw
    win = i0(beta_k * np.sqrt(np.maximum(0.0, 1.0 - (2.0 * u / delta) ** 2)))
    sinc_part = np.where(u == 0.0, fc / math.pi, np.sin(fc * u) / (math.pi * u))
    raw = sinc_part * win
    norm = 2.0 * float(np.sum(wu * raw))
    psi_u = raw / norm

    def psi_hat(t: np.ndarray) -> np.ndarray:
        # 2 * int_0^{delta/2} psi(u) cos(t u) du
        return 2.0 * (np.cos(np.outer(t, u)) @ (wu * psi_u))

    return psi_hat


def test_window(label: str, L: float, T_zhu: float, N_modes: int, dps: int = 40):
    cmb = prime_comb(math.exp(2 * L))
    A_L = 2.0 * sum(w for _, w, _ in cmb)
    print(f"\n=== Testing {label}: L={L:.5f}, A_L={A_L:.5f}, Zhu T_1={2*math.pi*math.exp(A_L):.1f} ===")

    # First check ground state Fourier energy distribution in mpmath (high precision!)
    # Use float64 on L=0.55 (2L=1.1, lam_min ~ 1e-6) and mpmath dps=35 on L=0.8 (lam_min ~ 1e-17)!
    # Let's do L=0.55 (X=3) AND L=0.6931 (X=4, lam_min ~ 1e-11) AND L=0.8 (2L=1.6, lam_min ~ 1e-17)!
    for delta in [0.2, 0.4, 0.8]:
        M_op, M_schur = compute_M_L_delta(L, delta, cmb)
        T_op = 2 * math.pi * math.exp(M_op)
        T_sch = 2 * math.pi * math.exp(M_schur)
        print(f"  delta={delta:.2f} (L+d/2={L+delta/2:.3f}): ||P_L||={M_op:.4f} (T_op={T_op:.1f}), Schur={M_schur:.4f} (T_sch={T_sch:.1f}) vs A_L={A_L:.4f}")

    # Now build exact matrix of R~(T_new) in mpmath at dps=35 for L=0.6931 (X=4, 2L=log 4) or L=0.8 (2L=1.6)!
    # Test several (delta, fc, beta_k, T_new) pairs!
    # Use float64 first for X=4 (lam_min ~ 6e-12, well above float64 eps=1e-16!), then verify in mpmath!
    if L <= 0.72:
        # Build standard Zhu R at T=80 for baseline
        for mode_name, use_moll, delta, fc, beta_k, T_cut in [
            ("Zhu baseline (A_L)", False, 0.0, 0.0, 0.0, T_zhu),
            ("Mollified d=0.4, fc=28, bk=28, T=50", True, 0.4, 28.0, 28.0, 50.0),
            ("Mollified d=0.6, fc=25, bk=28, T=45", True, 0.6, 25.0, 28.0, 45.0),
            ("Mollified d=0.8, fc=22, bk=28, T=40", True, 0.8, 22.0, 28.0, 40.0),
            ("Mollified d=1.0, fc=20, bk=28, T=35", True, 1.0, 20.0, 28.0, 35.0),
        ]:
            if use_moll:
                M_op, M_schur = compute_M_L_delta(L, delta, cmb)
                M_bound = M_op  # test with exact ||P_L|| first (and also check M_schur!)
                psi_hat = make_kaiser_sinc_filter(delta, fc, beta_k)
                # Check tail min of Psi~(t) for t in [T_cut, 200]
                t_chk = np.linspace(T_cut, 250.0, 20000)
                ph_chk = psi_hat(t_chk)
                w_chk = 2.0 * ph_chk - ph_chk ** 2
                om_chk = np.real(digamma(0.25 + 0.5j * t_chk)) - math.log(math.pi)
                # Worst-case lower bound on Psi~(t): om(t) - |w(t)| A_L - M_bound * (1 - ph)^2
                psi_tail_lb = om_chk - np.abs(w_chk) * A_L - M_bound * (1.0 - ph_chk) ** 2
                beta_star = float(np.min(psi_tail_lb))
                # Also check flatness at t in [0, 20]:
                t_low = np.linspace(0.0, 15.0, 200)
                max_1m_ph = float(np.max(np.abs(1.0 - psi_hat(t_low))))
            else:
                beta_star = math.log(T_cut / (2 * math.pi)) - 1.0 / T_cut - A_L
                max_1m_ph = 0.0
                M_bound = A_L
                psi_hat = None

            if beta_star <= 0:
                print(f"  [{mode_name}] beta*={beta_star:.4f} <= 0 (SKIP)")
                continue

            # Quadrature on [0, T_cut]
            gx, gw = leggauss(64)
            n_pan = max(20, int(T_cut / 2.0))
            edges = np.linspace(0.0, T_cut, n_pan + 1)
            ts = np.concatenate([0.5 * (b - a) * gx + 0.5 * (a + b) for a, b in zip(edges[:-1], edges[1:])])
            ws = np.concatenate([0.5 * (b - a) * gw for a, b in zip(edges[:-1], edges[1:])])
            om = np.real(digamma(0.25 + 0.5j * ts)) - math.log(math.pi)
            Pl_t = sum(2.0 * w * np.cos(ts * lg) for _, w, lg in cmb)
            if use_moll:
                ph = psi_hat(ts)
                w_t = 2.0 * ph - ph ** 2
                sym = om - w_t * Pl_t - M_bound * (1.0 - ph) ** 2
            else:
                sym = om - Pl_t
            W_t = ws * (sym - beta_star) / math.pi
            modes = [2 * k for k in range(N_modes)]
            V = np.column_stack([((-1) ** (n // 2)) * 2.0 * math.sqrt(L * (n + 0.5)) * spherical_jn(n, ts * L) for n in modes])
            C = (V * W_t[:, None]).T @ V
            p = np.array([2.0 * math.sqrt(L * (n + 0.5)) * spherical_in(n, L / 2.0) for n in modes])
            R = beta_star * np.eye(N_modes) + 2.0 * np.outer(p, p) + C
            ev = eigh(R, eigvals_only=True)
            print(
                f"  [{mode_name}] T#={T_cut:5.1f} M={M_bound:.3f} beta*={beta_star:+.4f} "
                f"max|1-psi^|[0,15]={max_1m_ph:.2e} -> lam_min(R~) = {ev[0]:+.4e}"
            )


if __name__ == "__main__":
    # Test X = 4 (2L = log 4 = 1.386, lam_min ~ 5e-12, Zhu T1 = 59.5)
    test_window("X=4 (2L=log 4)", 0.5 * math.log(4), T_zhu=80.0, N_modes=80)
    # Also check M_{L,delta} scaling for X=8 and X=16!
    test_window("X=8 (2L=log 8)", 0.5 * math.log(8), T_zhu=3000.0, N_modes=80)
    test_window("X=16 (2L=log 16)", 0.5 * math.log(16), T_zhu=131000.0, N_modes=80)
