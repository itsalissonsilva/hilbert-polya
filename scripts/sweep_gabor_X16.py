"""Sweep ALL exact tight-frame centers t_m = m * (2*pi/delta) covering [150, 300] on X=16
to select optimal (delta, beta, N, m_start, m_end) before writing the rigorous mpmath.iv certifier."""

from __future__ import annotations

import math
import numpy as np
from numpy.polynomial.legendre import leggauss
from scipy.linalg import eigh
from scipy.special import digamma, i0, spherical_jn

from probe_tight_frame_gabor import kaiser_hat_unnorm, kaiser_norm_c0, prime_comb


def full_sweep(X: int, delta: float, beta: float, N: int, t_lo: float, t_hi: float):
    L = 0.5 * math.log(X)
    h_t = 2.0 * math.pi / delta
    c0, chi_max, c0_delta = kaiser_norm_c0(delta, beta, h_t)
    # Choose Delta_int so sqrt((delta*Delta_int/2)^2 - beta^2) = 4.0 -> eps_stop = c0_delta / 4
    Delta_int = 2.0 * math.sqrt(beta * beta + 16.0) / delta
    eps_stop = c0_delta / 4.0

    # Check exact Bessel tail delta_pass(N)
    x = L * Delta_int
    log_jN = N * math.log(x) - sum(math.log(2 * k + 1) for k in range(1, N + 1))
    delta_pass = math.sqrt(Delta_int / math.pi) * chi_max * math.sqrt(2 * L * (2 * N + 1)) * math.exp(log_jN)

    m1 = int(math.floor(t_lo / h_t))
    m2 = int(math.ceil(t_hi / h_t))
    centers = [m * h_t for m in range(m1, m2 + 1)]
    M = len(centers)

    # Check coverage flatness 1 - W(t) on [150, 300] using exact complement sum!
    t_chk = np.linspace(150.0, 300.0, 1501)
    W_chk = np.zeros_like(t_chk)
    for tm in centers:
        v1 = c0 * kaiser_hat_unnorm(t_chk - tm, delta, beta)
        v2 = c0 * kaiser_hat_unnorm(t_chk + tm, delta, beta)
        W_chk += v1 * v1 + v2 * v2
    eps_flat = float(np.max(1.0 - W_chk))
    W_max = float(np.max(W_chk))

    # Quadrature on [-Delta_int, Delta_int]
    n_pan = max(10, int(math.ceil(2.0 * Delta_int / 8.0)))
    gx, gw = leggauss(36)
    edges = np.linspace(-Delta_int, Delta_int, n_pan + 1)
    s = np.concatenate([0.5 * (b - a) * gx + 0.5 * (a + b) for a, b in zip(edges[:-1], edges[1:])])
    ws = np.concatenate([0.5 * (b - a) * gw for a, b in zip(edges[:-1], edges[1:])])
    chi_sq = (c0 * kaiser_hat_unnorm(s, delta, beta)) ** 2
    K = len(s)
    ks = np.arange(N)
    J = np.empty((N, K), dtype=np.float64)
    Ls = L * s
    for k in range(N):
        J[k] = spherical_jn(k, Ls)
    E = (((-1j) ** ks)[:, None]) * np.sqrt(2.0 * L * (2.0 * ks + 1.0))[:, None] * J
    wG = (ws * chi_sq) / (2.0 * math.pi)
    G_mat = (E * wG[None, :]) @ E.conj().T
    G_mat = 0.5 * (G_mat + G_mat.conj().T)

    cmb = prime_comb(X)
    A_L = sum(2.0 * w for _, w, _ in cmb)
    eta_stop = (5.38 + A_L + 1.0) * (eps_stop ** 2)  # per-band stopband floor

    min_beta = 1e9
    worst_tm = -1.0
    worst_lam_gap = 1e9
    betas = []
    for tm in centers:
        t = tm + s
        P_val = np.zeros(K)
        for _, w, lg in cmb:
            P_val += 2.0 * w * np.cos(t * lg)
        Om_val = np.real(digamma(0.25 + 0.5j * t)) - math.log(math.pi)
        wW = (ws * chi_sq * (Om_val - P_val)) / (2.0 * math.pi)
        W_mat = (E * wW[None, :]) @ E.conj().T
        W_mat = 0.5 * (W_mat + W_mat.conj().T)

        # Find largest beta_m such that W_mat - beta_m * G_mat >= -eta_0 * I
        eta_0 = max(1e-13, 1e-12)
        lo_b, hi_b = -1.0, 2.0
        for _ in range(30):
            mid = 0.5 * (lo_b + hi_b)
            mev = float(eigh(W_mat - mid * G_mat, eigvals_only=True)[0])
            if mev >= -eta_0:
                lo_b = mid
            else:
                hi_b = mid
        betas.append((tm, lo_b))
        if lo_b < min_beta:
            min_beta = lo_b
            worst_tm = tm

    E_tot_est = 2.0 * M * eta_stop
    print(
        f"delta={delta:.2f} beta={beta:.0f} | h_t={h_t:.3f} M={M:2d} [{centers[0]:.1f},{centers[-1]:.1f}] "
        f"| Delta_int={Delta_int:.1f} N={N} delta_pass={delta_pass:.1e} | eps_stop={eps_stop:.2e} "
        f"| 1-W_min={eps_flat:.2e} W_max={W_max:.12f} | min_beta={min_beta:+.4f} (at t={worst_tm:.1f}) "
        f"| E_tot_est={E_tot_est:.2e}"
    )
    # Print the 4 lowest beta_m values
    betas_sorted = sorted(betas, key=lambda x: x[1])[:4]
    print("   lowest 4 bands:", ", ".join(f"t={t:.1f}: beta={b:+.4f}" for t, b in betas_sorted))


if __name__ == "__main__":
    for delta, beta, N, t_lo, t_hi in [
        (0.5, 18.0, 215, 115.0, 335.0),
        (0.6, 18.0, 185, 118.0, 332.0),
        (0.6, 20.0, 205, 115.0, 335.0),
        (0.6, 22.0, 220, 115.0, 335.0),
        (0.7, 20.0, 175, 120.0, 330.0),
        (0.8, 22.0, 170, 122.0, 328.0),
    ]:
        full_sweep(16, delta, beta, N, t_lo, t_hi)
