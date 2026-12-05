"""Fast design probe for an exact tight-frame Gabor intermediate-band proof on X=16, [150, 300].

Key identity (exact Poisson summation for compactly supported chi_0 on [-delta/2, delta/2]):
  For h_t <= 2*pi/delta, supp(chi_0 * chi_0) <= [-delta, delta], so
      sum_{m in Z} |chi_0^(t - m*h_t)|^2 == (2*pi / h_t) * ||chi_0||_2^2  IDENTICALLY for all t in R!
  Normalizing ||chi_0||_2 = sqrt(h_t / (2*pi)) gives an EXACT tight frame:
      W(t) := sum_{m in S} (|chi_0^(t - t_m)|^2 + |chi_0^(t + t_m)|^2) <= 1  for ALL t in R,
      1 - W(t) <= O(eps_stop^2)  for ALL t in [150, 300]!

Here we test pure Kaiser windows chi_0(u) = c0 * I_0(beta * sqrt(1 - (2u/delta)^2)) * 1_{|u|<=delta/2},
whose Fourier transform is ELEMENTARY AND CLOSED-FORM:
  chi_0^(s) = c0 * delta * sinh(sqrt(beta^2 - (delta*s/2)^2)) / sqrt(beta^2 - (delta*s/2)^2).

We check BOTH:
  (A) Pure constant-Lambda_m comparison: Lambda_m(eta) vs Omega(t_m - Delta_eff)
  (B) Direct band-localized Weil comparison: C_{chi_0}^* (Omega^{(t_m)} - P_L^{(t_m)}) C_{chi_0} >= beta_m C^* C - eta I
on the exact Legendre basis V_N of L^2(-L, L) (no physical-grid discretization error!).
"""

from __future__ import annotations

import math
import numpy as np
from numpy.polynomial.legendre import leggauss
from scipy.linalg import eigh
from scipy.special import digamma, i0, spherical_jn


def mangoldt(n: int) -> float:
    p = 2
    while p * p <= n:
        if n % p == 0:
            m = n
            while m % p == 0:
                m //= p
            return math.log(p) if m == 1 else 0.0
        p += 1
    return math.log(n)


def prime_comb(X: int):
    return [(n, mangoldt(n) / math.sqrt(n), math.log(n)) for n in range(2, X) if mangoldt(n) > 0]


def kaiser_hat_unnorm(s: np.ndarray, delta: float, beta: float) -> np.ndarray:
    z = 0.5 * delta * s
    out = np.empty_like(z, dtype=np.float64)
    inside = np.abs(z) < beta
    zi = z[inside]
    r = np.sqrt(beta * beta - zi * zi)
    out[inside] = delta * np.sinh(r) / r
    zo = z[~inside]
    ro = np.sqrt(np.maximum(0.0, zo * zo - beta * beta))
    small = ro < 1e-12
    val = np.empty_like(ro)
    val[small] = delta
    val[~small] = delta * np.sin(ro[~small]) / ro[~small]
    out[~inside] = val
    return out


def kaiser_norm_c0(delta: float, beta: float, h_t: float) -> tuple[float, float, float]:
    """Return (c0, chi_hat_max, eps_stop_at_2beta_over_delta_plus_1)."""
    gx, gw = leggauss(128)
    u = 0.25 * delta * (gx + 1.0)
    wu = 0.25 * delta * gw
    vals = i0(beta * np.sqrt(np.maximum(0.0, 1.0 - (2.0 * u / delta) ** 2)))
    l2_sq = 2.0 * float(np.sum(wu * vals * vals))
    # Want (2*pi / h_t) * c0^2 * l2_sq = 1
    c0 = math.sqrt(h_t / (2.0 * math.pi * l2_sq))
    chi_max = c0 * delta * math.sinh(beta) / beta
    return c0, chi_max, c0 * delta


def probe_kaiser_band(X: int, delta: float, beta: float, N: int, t_list: list[float]):
    L = 0.5 * math.log(X)
    h_t = 2.0 * math.pi / delta
    c0, chi_max, c0_delta = kaiser_norm_c0(delta, beta, h_t)
    Delta_stop = 2.0 * beta / delta
    # Choose integration cutoff slightly past Delta_stop so sqrt((delta*s/2)^2 - beta^2) >= 2
    Delta_int = math.sqrt((beta ** 2 + 4.0) * 4.0) / delta
    eps_stop = c0_delta / 2.0  # exact upper bound on |chi_0^(s)| for |s| >= Delta_int

    # Check Bessel tail delta_pass(N) at x = L * Delta_int
    x = L * Delta_int
    # log(x^N / (2N+1)!!) ~ N*log(x) - (N+0.5)*log(2N+1) + N
    log_jN = N * math.log(x) - sum(math.log(2 * k + 1) for k in range(1, N + 1))
    delta_pass = math.sqrt(Delta_int / math.pi) * chi_max * math.sqrt(2 * L * (2 * N + 1)) * math.exp(log_jN)

    # Compute P_L Schur norm on [-L', L']
    Lp = L + 0.5 * delta
    cmb = prime_comb(X)
    # Exact Schur upper bound M_schur on [-L', L'] (piecewise constant!)
    pts = {-Lp, Lp}
    for _, _, lg in cmb:
        if -Lp + lg <= Lp:
            pts.add(-Lp + lg)
        if Lp - lg >= -Lp:
            pts.add(Lp - lg)
    spts = sorted(pts)
    M_schur = 0.0
    for a, b in zip(spts[:-1], spts[1:]):
        u = 0.5 * (a + b)
        rs = sum(w * ((1 if u - lg >= -Lp else 0) + (1 if u + lg <= Lp else 0)) for _, w, lg in cmb)
        if rs > M_schur:
            M_schur = rs

    print(
        f"=== X={X} (2L={2*L:.4f}), delta={delta}, beta={beta}, h_t={h_t:.3f}, "
        f"Delta_int={Delta_int:.2f}, chi_max={chi_max:.4f}, eps_stop={eps_stop:.2e}, "
        f"N={N}, delta_pass={delta_pass:.2e}, M_schur(L')={M_schur:.3f} ==="
    )

    # Composite GL quadrature on [-Delta_int, Delta_int]
    n_pan = max(8, int(math.ceil(2.0 * Delta_int / 8.0)))
    n_gl = 40
    gx, gw = leggauss(n_gl)
    edges = np.linspace(-Delta_int, Delta_int, n_pan + 1)
    s_nodes = []
    s_weights = []
    for a, b in zip(edges[:-1], edges[1:]):
        s_nodes.append(0.5 * (b - a) * gx + 0.5 * (a + b))
        s_weights.append(0.5 * (b - a) * gw)
    s = np.concatenate(s_nodes)
    ws = np.concatenate(s_weights)
    chi_s = c0 * kaiser_hat_unnorm(s, delta, beta)
    chi_sq = chi_s * chi_s

    # Precompute e_k^(s) = (-i)^k * sqrt(2L*(2k+1)) * j_k(L*s), shape (N, K)
    K = len(s)
    ks = np.arange(N)
    Ls = L * s
    # Compute j_k(Ls)
    J = np.empty((N, K), dtype=np.float64)
    for k in range(N):
        J[k] = spherical_jn(k, Ls)
    scales = np.sqrt(2.0 * L * (2.0 * ks + 1.0))[:, None]
    phases = ((-1j) ** ks)[:, None]
    E = phases * scales * J  # (N, K) complex

    # Gram matrix G = (1/2pi) E diag(ws * chi_sq) E^*
    wG = (ws * chi_sq) / (2.0 * math.pi)
    G_mat = (E * wG[None, :]) @ E.conj().T
    G_mat = 0.5 * (G_mat + G_mat.conj().T)

    # Check G_mat <= I
    g_eigs = eigh(G_mat, eigvals_only=True)
    print(f"  Gram G_mat = C^* C on V_N: min_eig={g_eigs[0]:.2e}, max_eig={g_eigs[-1]:.6f}")

    # Test each t_m
    for tm in t_list:
        t = tm + s
        # P_L(t) = sum 2*w*cos(t * lg)
        P_val = np.zeros(K)
        for _, w, lg in cmb:
            P_val += 2.0 * w * np.cos(t * lg)
        Om_val = np.real(digamma(0.25 + 0.5j * t)) - math.log(math.pi)
        om_center = float(np.real(digamma(0.25 + 0.5j * tm)) - math.log(math.pi))
        om_min_int = float(np.real(digamma(0.25 + 0.5j * (tm - Delta_int))) - math.log(math.pi))

        # (A) Pure constant Lambda_m: C^* (P_L^{(tm)} - lam I) C <= eta I
        wP = (ws * chi_sq * P_val) / (2.0 * math.pi)
        P_mat = (E * wP[None, :]) @ E.conj().T
        P_mat = 0.5 * (P_mat + P_mat.conj().T)

        eta_test = max(1e-10, 100.0 * (eps_stop ** 2))
        lo, hi = 0.0, M_schur + 1.0
        for _ in range(36):
            mid = 0.5 * (lo + hi)
            mev = float(eigh(P_mat - mid * G_mat, eigvals_only=True)[-1])
            if mev <= eta_test:
                hi = mid
            else:
                lo = mid
        lam_m = hi

        # (B) Direct band Weil form: C^* (Omega^{(tm)} - P_L^{(tm)} - beta_m I) C >= -eta I
        wW = (ws * chi_sq * (Om_val - P_val)) / (2.0 * math.pi)
        W_mat = (E * wW[None, :]) @ E.conj().T
        W_mat = 0.5 * (W_mat + W_mat.conj().T)
        lo_b, hi_b = -2.0, om_center
        for _ in range(36):
            mid = 0.5 * (lo_b + hi_b)
            mev = float(eigh(W_mat - mid * G_mat, eigvals_only=True)[0])
            if mev >= -eta_test:
                lo_b = mid
            else:
                hi_b = mid
        beta_direct = lo_b

        print(
            f"  t_m={tm:6.1f} | Om(tm)={om_center:5.3f}, Om(tm-D)={om_min_int:5.3f} | "
            f"Lam_m={lam_m:5.3f} (const margin={om_min_int-lam_m:+.3f}) | "
            f"direct beta_m={beta_direct:+.3f} (vs Om(tm)-Lam={om_center-lam_m:+.3f})"
        )


if __name__ == "__main__":
    for delta, beta, N in [
        (0.8, 16.0, 130),
        (1.0, 16.0, 110),
        (1.0, 20.0, 130),
        (1.2, 20.0, 115),
        (1.2, 24.0, 135),
    ]:
        probe_kaiser_band(16, delta, beta, N, [130.0, 150.0, 180.0, 220.0, 260.0, 300.0])
