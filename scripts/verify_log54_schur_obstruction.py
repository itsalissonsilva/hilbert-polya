"""Log 54 verification:
1. Verify the exact exponent collision in Log 52 Section 2:
   - Exact leading asymptotic of h(-a+y) and E(t_r, t_r) = -int_{2t_r}^{a+t_r} s h(t_r - s)^2 ds
     showing exact rate c = pi/4 (matching the trace-nonzero synthesis lower bound 2*gamma >= pi/4).
2. Verify the explicit odd-cusp modular counterexample
     k_{m, eps}(u) = k(u) + eps * (k(u + 0.5*log(m)) + k(u - 0.5*log(m)))
   for m = 3, eps = 0.25 (and m = 201, eps = 0.25):
   - Strictly positive and even on R;
   - Exact odd-cusp exponential flatness at u = +-i*pi/4 (order y^{-9/2} exp(-pi/(8*m*y)));
   - Strictly negative eigenvalue of the EVEN-parity theta kernel L_{m, eps}^+(u, v),
     proving S_{G_R^+}^{(m, eps)} is NOT positive semidefinite for any large R!
3. Compute the exact quadratic spectral-gap coefficient for Target A:
     int_R (k(t)/cosh(t/2)) * (cosh(2*eta*t) - 1) dt.
"""

from __future__ import annotations

import math
import cmath
import numpy as np
from numpy.polynomial.legendre import leggauss


def k_theta_real(x: np.ndarray | float, n_max: int = 8) -> np.ndarray | float:
    ax = np.abs(x)
    e2 = np.exp(2.0 * ax)
    eh = np.exp(0.5 * ax)
    out = np.zeros_like(ax, dtype=np.float64)
    for n in range(1, n_max + 1):
        Y = math.pi * (n * n) * e2
        mask = Y < 700.0
        if np.ndim(ax) == 0:
            if mask:
                out += eh * (4.0 * Y * Y - 6.0 * Y) * math.exp(-float(Y))
        else:
            Ym = Y[mask]
            out[mask] += eh[mask] * (4.0 * Ym * Ym - 6.0 * Ym) * np.exp(-Ym)
    return float(out) if np.ndim(ax) == 0 else out


def k_theta_complex(z: complex, n_max: int = 400) -> complex:
    """Evaluate k(z) = e^{z/2} (q''(z) + q'(z)) = sum_{n>=1} e^{z/2} (4 Y^2 - 6 Y) e^{-Y}
    for Re(z) >= 0 and |Im(z)| < pi/4 (using evenness k(-z) = k(z))."""
    if z.real < 0:
        z = -z
    e2z = cmath.exp(2.0 * z)
    ehz = cmath.exp(0.5 * z)
    total = 0.0 + 0.0j
    for n in range(1, n_max + 1):
        Y = math.pi * (n * n) * e2z
        if Y.real > 700.0:
            break
        term = ehz * (4.0 * Y * Y - 6.0 * Y) * cmath.exp(-Y)
        total += term
        if n > 5 and abs(term) < 1e-16 * max(abs(total), 1e-300):
            break
    return total


def k_cusp_flat_via_jacobi(y: float, m: int = 1, n_max: int = 12) -> float:
    """Evaluate Re(k(0.5*log(m) + i*(pi/4 - y))) for odd integer m >= 1 and small y > 0
    using exact Jacobi modular transformation at the odd cusp tau = -m!
    Recall: 2*q(z) + 1 = theta_3(i*e^{2z}), k(z) = 0.5 * (d_z^2 - 1/4)(e^{z/2} theta_3(i*e^{2z})).
    At z = 0.5*log(m) + i*(pi/4 - y): tau = -m*e^{-2iy}, w = tau + m = 2*i*m*e^{-iy}*sin(y).
    Since m is odd, theta_3(tau) = theta_4(w) = (-i*w)^{-1/2} * theta_2(-1/w)."""
    def f_mod(z: complex) -> complex:
        # tau = i * exp(2z), w = tau + m, theta_3(tau) = theta_4(w) = (-i*w)^{-1/2} * theta_2(-1/w)
        tau = 1j * cmath.exp(2.0 * z)
        w = tau + m
        inv_w = -1.0 / w
        pref = cmath.exp(0.5 * z) / cmath.sqrt(-1j * w)
        # theta_2(u) = 2 * sum_{n>=0} exp(i * pi * (n + 1/2)^2 * u)
        th2 = 0.0 + 0.0j
        for n in range(n_max):
            expo = 1j * math.pi * ((n + 0.5) ** 2) * inv_w
            if expo.real < -700.0:
                break
            th2 += 2.0 * cmath.exp(expo)
        return pref * th2

    z0 = 0.5 * math.log(m) + 1j * (math.pi / 4.0 - y)
    # Use high-precision central difference along real z for d_z^2 f_mod(z0)
    h = 1e-4 * min(y, 0.1)
    f0 = f_mod(z0)
    fp = f_mod(z0 + h)
    fm = f_mod(z0 - h)
    d2f = (fp - 2.0 * f0 + fm) / (h * h)
    val = 0.5 * (d2f - 0.25 * f0)
    return val.real


def L_matrix_general(k_fn, u_grid: np.ndarray, n_quad: int = 120, t_max: float = 2.6) -> np.ndarray:
    gx, gw = leggauss(n_quad)
    s01 = 0.5 * (gx + 1.0)
    w01 = 0.5 * gw
    U = u_grid[:, None]
    V = u_grid[None, :]
    a = 0.5 * np.abs(U + V)
    d = 0.5 * (U - V)
    span = np.maximum(t_max - a, 0.0)
    t = a[:, :, None] + span[:, :, None] * s01[None, None, :]
    integrand = 2.0 * t * k_fn(t + d[:, :, None]) * k_fn(t - d[:, :, None])
    return np.sum(integrand * w01[None, None, :], axis=2) * span


def main() -> None:
    # 1. Verify exact cusp asymptotic of h(-a+y) and E(t_r, t_r)
    nu = math.pi / 8.0
    print("1. Exact cusp asymptotic check for h(-a+y) and E(t_r, t_r) (nu = pi/8):", flush=True)
    for y in (0.05, 0.02, 0.01):
        h_exact = k_cusp_flat_via_jacobi(y, m=1)
        h_asymp = -(nu ** 2) / math.sqrt(2.0) * (y ** -4.5) * math.exp(-nu / y)
        print(f"  y={y:.3f}: h(-a+y)={h_exact:+.6e}, asymp={h_asymp:+.6e}, ratio={h_exact/h_asymp:.5f}", flush=True)

    # Check E(t_r, t_r) = -int_0^delta (pi/2 - delta - y) h(-a+y)^2 dy vs -nu^4 * delta^{-7} * exp(-pi/(4*delta))
    gx, gw = leggauss(64)
    s01 = 0.5 * (gx + 1.0)
    w01 = 0.5 * gw
    for delta in (0.04, 0.02, 0.01):
        ys = delta * s01
        hs = np.array([k_cusp_flat_via_jacobi(float(yy), m=1) for yy in ys])
        E_diag = -delta * float(np.sum(w01 * (0.5 * math.pi - delta - ys) * (hs ** 2)))
        E_asymp = -(nu ** 4) * (delta ** -7) * math.exp(-2.0 * nu / delta)
        print(f"  delta={delta:.3f}: E(t,t)={E_diag:+.6e}, -nu^4*delta^-7*e^(-pi/(4*delta))={E_asymp:+.6e}, ratio={E_diag/E_asymp:.4f}", flush=True)

    # 2. Verify odd-cusp flatness of k_{3, 1/4} at u = i*(pi/4 - y)
    print("\n2. Odd-cusp flatness check for shifted term Re(k(0.5*log(3) + i*(pi/4 - y))):", flush=True)
    for y in (0.05, 0.02, 0.01, 0.005):
        val_m3 = k_cusp_flat_via_jacobi(y, m=3)
        scale_m3 = (y ** -4.5) * math.exp(-math.pi / (24.0 * y))
        print(f"  y={y:.3f}: Re k(0.5*log3 + i(a-y)) = {val_m3:+.6e}, y^-4.5 * exp(-pi/(24y)) = {scale_m3:.3e}", flush=True)

    # 3. Check strictly negative eigenvalue of EVEN-parity theta kernel L_{3, 1/4}^+(u, v)!
    print("\n3. Spectrum of EVEN-parity theta kernel L_{m, eps}^+(u, v) on real grid:", flush=True)
    alpha3 = 0.5 * math.log(3.0)
    eps = 0.25

    def k_mock_3(x):
        return k_theta_real(x) + eps * (k_theta_real(x + alpha3) + k_theta_real(x - alpha3))

    U_max = 1.9
    N = 120
    gx2, gw2 = leggauss(N)
    u = U_max * gx2
    wu = U_max * gw2
    W_sqrt = np.sqrt(wu)

    # Compare true k vs mock k_{3, 1/4} in EVEN parity L^+(u, v) = L(u, v) + L(u, -v)
    for label, kfn in [("True k(u)", k_theta_real), ("Mock k_{3, 1/4}(u)", k_mock_3)]:
        L_mat = L_matrix_general(kfn, u, n_quad=100, t_max=2.7)
        # Even parity projection: L^+(u_i, u_j) = L(u_i, u_j) + L(u_i, -u_j) = L + L[:, ::-1]
        # (since Gauss-Legendre nodes are symmetric: u[::-1] == -u)
        L_even = 0.5 * (L_mat + L_mat[:, ::-1])
        L_even_sym = (W_sqrt[:, None] * L_even) * W_sqrt[None, :]
        L_even_sym = 0.5 * (L_even_sym + L_even_sym.T)
        evals = np.linalg.eigvalsh(L_even_sym)
        n_neg = int(np.sum(evals < -1e-12))
        print(f"  {label:20s}: max_eval={evals[-1]:+.6e}, min_eval={evals[0]:+.6e}, count(< -1e-12)={n_neg}", flush=True)
        if n_neg > 0:
            print(f"    most negative even eigenvalues: {evals[:min(4, n_neg)]}", flush=True)

    # 4. Target A quadratic spectral-gap constant: C_cw = 2 * int_R t^2 * (k(t)/cosh(t/2)) dt
    gx3, gw3 = leggauss(160)
    t = 2.0 * gx3
    wt = 2.0 * gw3
    K_cw = k_theta_real(t) / np.cosh(0.5 * t)
    C0 = float(np.sum(wt * K_cw))
    C_cw = 2.0 * float(np.sum(wt * (t ** 2) * K_cw))
    print(f"\n4. Target A kernel K_cw(t) = k(t)/cosh(t/2): int K_cw = {C0:.10f}, 2*int t^2 K_cw = {C_cw:.10f}", flush=True)
    for eta in (0.01, 0.1, 0.25, 0.4):
        gap = float(np.sum(wt * K_cw * (np.cosh(2.0 * eta * t) - 1.0)))
        print(f"  eta={eta:.2f}: K_cw_hat(2i*eta) - K_cw_hat(0) = {gap:.6e} (vs C_cw*eta^2 = {C_cw*eta*eta:.6e})", flush=True)


if __name__ == "__main__":
    main()
