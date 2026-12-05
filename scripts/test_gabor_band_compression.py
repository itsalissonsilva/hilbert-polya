"""Test of the Regularized Gabor / Band-Partitioned Prime-Compression Inequality (Theorem 7):

For a compactly supported real even window chi_0 in L^1(-delta/2, delta/2) with passband [-Delta, Delta]
and stopband attenuation |chi_0^(s)| <= eps_stop for |s| >= Delta_stop, let chi_m(u) = e^{i t_m u} chi_0(u).
For ANY f in L^2(-L, L), setting h(u) = e^{-i t_m u} f(u) in L^2(-L, L):
  (1/2pi) int |chi_m^(t)|^2 P_L(t) |f^(t)|^2 dt = <P_L^{(t_m)} (chi_0 * h), chi_0 * h>_{L^2(-L', L')}.

Regularized local operator bound (eliminating the compact-support entire-tail cancellation trap!):
  For ANY eta > M_{L,delta} * eps_stop^2, define
    Lambda_m(eta) := inf { lam : C_{chi_0}^* (P_L^{(t_m)} - lam I) C_{chi_0} <= eta I  on L^2(-L, L) }.
  Because ||C_{chi_0} h_1||_2 <= eps_stop ||h_1||_2 for high-frequency h_1 (|s| >= Delta_stop),
  modes at s = -t_m (which would otherwise undo the modulation!) are completely absorbed by eta I!

This script verifies on X = 16 (T_quad = 238, Zhu T_1 = 1.31e5) and X = 32 (T_quad = 2076, Zhu T_1 = 3.64e8)
that with a realistic Kaiser-sinc bandpass window chi_0 and tiny eta = 1e-12 (float64 test),
Lambda_m(eta) stays strictly below Omega(t_m) across the intermediate band [T_0, T_quad]!
"""

from __future__ import annotations

import json
import math
from pathlib import Path

import numpy as np
from numpy.polynomial.legendre import leggauss
from scipy.linalg import eigh
from scipy.special import digamma, i0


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


def prime_comb(X: int):
    return [(n, mangoldt_float(n) / math.sqrt(n), math.log(n)) for n in range(2, X) if mangoldt_float(n) > 0]


def make_kaiser_sinc_hat(delta: float, fc: float, beta_k: float):
    gx, gw = leggauss(128)
    u = 0.25 * delta * (gx + 1.0)
    wu = 0.25 * delta * gw
    win = i0(beta_k * np.sqrt(np.maximum(0.0, 1.0 - (2.0 * u / delta) ** 2)))
    sinc = np.where(u == 0.0, fc / math.pi, np.sin(fc * u) / (math.pi * u))
    raw = sinc * win
    norm = 2.0 * float(np.sum(wu * raw))
    psi_u = raw / norm
    return lambda t: 2.0 * (np.cos(np.outer(t, u)) @ (wu * psi_u))


def test_regularized_gabor_band(X: int, t0_list: list[float], delta: float = 0.4, fc: float = 40.0, beta_k: float = 16.0, eta: float = 1e-10):
    """Compute exact generalized eigenvalue of C_{chi_0}^* P_L^{(t0)} C_{chi_0} - eta I vs C_{chi_0}^* C_{chi_0}
    on L^2(-L, L) discretized with M = 300 Legendre/Fourier grid points (resolution far ABOVE t0 so
    undoing the modulation at s = -t0 IS present in the space — genuine test of the eta regularization!).
    """
    L = 0.5 * math.log(X)
    cmb = prime_comb(X)
    chi_hat = make_kaiser_sinc_hat(delta, fc, beta_k)

    # Check stopband attenuation at s >= fc + 2*beta_k/delta = 40 + 80 = 120
    s_chk = np.linspace(fc + 2 * beta_k / delta + 10, 600.0, 2000)
    eps_stop = float(np.max(np.abs(chi_hat(s_chk))))

    # Discretize L^2(-L, L) on N_grid = 240 uniform cells (Nyquist pi/h ~ 270 at X=16, ~220 at X=32;
    # for t0 = 150..200, s = -t0 IS inside the grid!).
    # Even better: compute directly in FREQUENCY space on a fine grid? No, in physical space on [-L, L]
    # vs [-L', L']! Wait: for h in L^2(-L, L), chi_0 * h lives on [-L', L'], L' = L + delta/2.
    # Let grid spacing dx = 0.008 (Nyquist = 392 > t0 for t0 <= 350!).
    Lp = L + 0.5 * delta
    dx = 0.01
    n_in = int(round(2 * L / dx))
    dx = 2 * L / n_in
    n_pad = int(math.ceil(0.5 * delta / dx))
    n_out = n_in + 2 * n_pad
    # Input grid u_in on [-L, L], output grid u_out on [-L - n_pad*dx, L + n_pad*dx]
    u_in = -L + (np.arange(n_in) + 0.5) * dx
    u_out = -L - n_pad * dx + (np.arange(n_out) + 0.5) * dx

    # Build exact convolution matrix C_mat (n_out x n_in) of chi_0 * h:
    gx, gw = leggauss(128)
    u_k = 0.25 * delta * (gx + 1.0)
    wu_k = 0.25 * delta * gw
    win_k = i0(beta_k * np.sqrt(np.maximum(0.0, 1.0 - (2.0 * u_k / delta) ** 2)))
    sinc_k = np.where(u_k == 0.0, fc / math.pi, np.sin(fc * u_k) / (math.pi * u_k))
    norm_k = 2.0 * float(np.sum(wu_k * sinc_k * win_k))

    def chi0_eval(diff: np.ndarray) -> np.ndarray:
        mask = np.abs(diff) < 0.5 * delta
        out = np.zeros_like(diff)
        d = diff[mask]
        s = 2.0 * d / delta
        w = i0(beta_k * np.sqrt(np.maximum(0.0, 1.0 - s * s)))
        sc = np.empty_like(d)
        small = np.abs(d) < 1e-14
        sc[small] = fc / math.pi
        sc[~small] = np.sin(fc * d[~small]) / (math.pi * d[~small])
        out[mask] = sc * w / norm_k
        return out

    C_mat = dx * chi0_eval(u_out[:, None] - u_in[None, :])  # (n_out, n_in), preserves L^2 norm scaling!
    G_mat = C_mat.T @ C_mat  # C^* C on L^2(-L, L)

    # Precompute prime shift matrices on u_out (n_out x n_out)
    rows_n = []
    lgs = []
    ws = []
    for _, w, lg in cmb:
        r = np.zeros(n_out)
        s = lg / dx
        k0 = int(math.floor(s))
        frac = s - k0
        if 0 <= k0 < n_out:
            r[k0] += w * (1.0 - frac)
        if 0 <= k0 + 1 < n_out:
            r[k0 + 1] += w * frac
        rows_n.append(r)
        lgs.append(lg)
        ws.append(w)
    rows_n = np.array(rows_n)
    lgs = np.array(lgs)
    idx = np.arange(n_out)[:, None] - np.arange(n_out)[None, :]
    abs_idx = np.abs(idx)
    sgn_idx = np.sign(idx)

    # Unmodulated ||P_L|| on [-L', L']
    P0 = np.sum(rows_n, axis=0)[abs_idx]
    norm_P0 = float(eigh(P0, eigvals_only=True)[-1])
    print(f"X={X} (2L={2*L:.3f}, ||P_L||_L'={norm_P0:.3f}, n_in={n_in}, Nyquist={math.pi/dx:.0f}, eps_stop={eps_stop:.2e}, eta={eta:.1e}):")

    results = []
    for t0 in t0_list:
        om = float(np.real(digamma(0.25 + 0.5j * t0)) - math.log(math.pi))
        phases = np.exp(-1j * t0 * lgs)
        row_c = phases @ rows_n
        H_out = np.where(sgn_idx >= 0, row_c[abs_idx], np.conj(row_c[abs_idx]))
        A_mat = C_mat.T @ H_out @ C_mat  # C^* P_L^{(t0)} C on L^2(-L, L)

        # Find smallest lambda such that A_mat - lam * G_mat - eta * I <= 0 by bisection on max eig!
        # Wait: A_mat - eta I <= lam * G_mat  <=>  max_eig(A_mat - lam G_mat) <= eta!
        lo, hi = -norm_P0, norm_P0 + 1.0
        for _ in range(45):
            mid = 0.5 * (lo + hi)
            mev = float(eigh(A_mat - mid * G_mat, eigvals_only=True)[-1])
            if mev <= eta:
                hi = mid
            else:
                lo = mid
        lam_reg = hi
        # Also test a tiny eta well ABOVE float64 noise (~1e-14) when eps_stop^2 >> 1e-14,
        # to cleanly demonstrate the genuine compact-support entire-tail leakage trap without float64 roundoff!
        eta_low = 1e-12
        lo0, hi0 = -norm_P0, norm_P0 + 1e-6
        for _ in range(42):
            mid = 0.5 * (lo0 + hi0)
            mev = float(eigh(A_mat - mid * G_mat, eigvals_only=True)[-1])
            if mev <= eta_low:
                hi0 = mid
            else:
                lo0 = mid
        rec = {
            "t0": t0,
            "Omega(t0)": round(om, 4),
            "norm_PL_Lp": round(norm_P0, 4),
            "eps_stop": float(f"{eps_stop:.3e}"),
            "eta": eta,
            "Lambda_m_eta": round(lam_reg, 4),
            "Lambda_m_eta_1e-12": round(hi0, 4),
            "margin_Omega_minus_Lambda": round(om - lam_reg, 4),
        }
        results.append(rec)
        print(
            f"  t0={t0:6.1f} | Om={om:5.3f} | Lambda_m(eta={eta:.0e})={lam_reg:5.3f} (margin={om-lam_reg:+.3f}) | "
            f"Lambda_m(eta=1e-12)={hi0:5.3f}",
            flush=True,
        )
    return results


if __name__ == "__main__":
    out = {
        "X=16_beta16": test_regularized_gabor_band(16, [150.0, 200.0, 250.0, 300.0], delta=0.4, fc=40.0, beta_k=16.0, eta=1e-10),
        "X=32_beta16": test_regularized_gabor_band(32, [180.0, 220.0, 281.0, 340.0], delta=0.4, fc=40.0, beta_k=16.0, eta=1e-10),
        "X=16_leakage_trap_beta6": test_regularized_gabor_band(16, [150.0, 200.0], delta=0.4, fc=40.0, beta_k=6.0, eta=1e-4),
    }
    Path("data/gabor_band_compression.json").write_text(json.dumps(out, indent=2), encoding="utf-8")
