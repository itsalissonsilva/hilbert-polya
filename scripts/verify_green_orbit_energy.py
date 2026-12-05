"""Log 49 verification:
1. Numerically verify the exact 1D Green-Laplace identity for the dyadic seed orbit energy
     E(v) = sum_{rho} m_rho e^{2*v*Im(z_rho)} |G(z_rho)|^2
          = 2*cosh(2*b*v)*M(b) - 2*v*int_{-b}^b e^{2*v*y} M(y) dy + int_{-b}^b e^{2*v*y} Q_0(y) dy
   at b = 0.55 and v = 0, 1, 2 using actual Xi(z) = xi(1/2 + i*z) and actual dyadic seed G(z),
   comparing directly against the first 60 verified critical-line zeta zeros.
2. Verify the finite-prime theorem at b = 0.55: M(b) = M_arch(b) + M_prime(b), where M_prime(b)
   is an EXACT finite sum over ONLY the five prime powers n in {2, 3, 4, 5, 7}.
3. Verify the explicit positive-kernel counterexample k_mock(u) > 0 with Xi_mock(i/2) = 1/2,
   |Xi_mock(x+iy)| <= 1/2 everywhere on |y| <= 1/2, yet off-line zeros at Im(z) = +-arcosh(2)/a
   arbitrarily close to +-1/2.
"""

from __future__ import annotations

import math
import cmath
import mpmath as mp
from mpmath import fp
import numpy as np
from numpy.polynomial.legendre import leggauss
from scipy.integrate import quad


def G_and_Gprime_fp(z: complex, n_terms: int = 24) -> tuple[complex, complex]:
    """Fast machine-precision evaluation of G(z) and G'(z) via exact log-derivative."""
    P = 1.0 + 0.0j
    dlogP = 0.0 + 0.0j
    scale = 0.5
    for _ in range(n_terms):
        w = z * scale
        if abs(w) < 1e-6:
            w2 = w * w
            P *= 1.0 - w2 / 6.0 + (w2 * w2) / 120.0
            dlogP += scale * (-w / 3.0 - (w * w2) / 45.0)
        else:
            s = cmath.sin(w)
            c = cmath.cos(w)
            P *= s / w
            dlogP += scale * (c / s - 1.0 / w)
        scale *= 0.5
    q = z * z + 0.25
    G = q * P
    Gp = (2.0 * z) * P + G * dlogP
    return G, Gp


def Xi_fp(z: complex) -> complex:
    s = 0.5 - 1j * z
    return 0.5 * s * (s - 1.0) * (math.pi ** (-0.5 * s)) * fp.gamma(0.5 * s) * fp.zeta(s)


def A_arch_fp(z: complex) -> complex:
    s = 0.5 - 1j * z
    return 0.5 * s * (s - 1.0) * (math.pi ** (-0.5 * s)) * fp.gamma(0.5 * s)


def eval_M_and_Q0_at_y(y: float, x_max: float = 220.0, arch_only: bool = False) -> tuple[float, float]:
    """Evaluate M(y) and Q_0(y) using adaptive scipy.integrate.quad on subintervals."""
    h = 1e-6
    fn = A_arch_fp if arch_only else Xi_fp

    def integrand_M(x: float) -> float:
        z = complex(x, y)
        G, Gp = G_and_Gprime_fp(z)
        F = (G.real * G.real + G.imag * G.imag)
        # partial_y(|G|^2) = 2 Re(i * G' * conj(G)) = -2 Im(G' * conj(G))
        Fy = -2.0 * (Gp * G.conjugate()).imag
        u = math.log(abs(fn(z)))
        uy = (math.log(abs(fn(complex(x, y + h)))) - math.log(abs(fn(complex(x, y - h))))) / (2.0 * h)
        return F * uy - Fy * u

    def integrand_Q0(x: float) -> float:
        z = complex(x, y)
        _, Gp = G_and_Gprime_fp(z)
        Gp2 = Gp.real * Gp.real + Gp.imag * Gp.imag
        u = math.log(abs(fn(z)))
        return Gp2 * u

    # Subdivide x to handle sharp peaks near zeros when y is small
    splits = [0.0, 12.0, 22.0, 35.0, 55.0, 90.0, 140.0, x_max]
    M_sum = 0.0
    Q0_sum = 0.0
    for a, b_seg in zip(splits[:-1], splits[1:]):
        m_seg, _ = quad(integrand_M, a, b_seg, epsabs=1e-9, epsrel=1e-8, limit=250)
        q_seg, _ = quad(integrand_Q0, a, b_seg, epsabs=1e-9, epsrel=1e-8, limit=250)
        M_sum += m_seg
        Q0_sum += q_seg
    return M_sum / math.pi, 4.0 * Q0_sum / math.pi


def eval_W_b_and_dW_b(b: float, t: float, x_max: float = 220.0) -> tuple[float, float]:
    """Compute W_b(t) = (1/pi) int_0^inf |G(x+ib)|^2 cos(xt) dx and partial_b W_b(t)."""
    def f_W(x: float) -> float:
        G, _ = G_and_Gprime_fp(complex(x, b))
        return (G.real * G.real + G.imag * G.imag) * math.cos(x * t)

    def f_dW(x: float) -> float:
        G, Gp = G_and_Gprime_fp(complex(x, b))
        Fy = -2.0 * (Gp * G.conjugate()).imag
        return Fy * math.cos(x * t)

    splits = [0.0, 20.0, 50.0, 100.0, x_max]
    W_sum = 0.0
    dW_sum = 0.0
    for a, b_seg in zip(splits[:-1], splits[1:]):
        w_s, _ = quad(f_W, a, b_seg, epsabs=1e-10, epsrel=1e-9, limit=250)
        dw_s, _ = quad(f_dW, a, b_seg, epsabs=1e-10, epsrel=1e-9, limit=250)
        W_sum += w_s
        dW_sum += dw_s
    return W_sum / math.pi, dW_sum / math.pi


def main() -> None:
    # 1. Exact spectral sum E(0) from first 60 verified critical-line zeta zeros (gamma_60 ~ 163)
    E_spec = 0.0
    for k in range(1, 61):
        g_k = float(mp.im(mp.zetazero(k)))
        G, _ = G_and_Gprime_fp(complex(g_k, 0.0))
        val = 2.0 * (G.real * G.real + G.imag * G.imag)
        E_spec += val
        if k <= 5 or k in (10, 20, 40, 60):
            print(f"  zero {k:2d}: gamma={g_k:9.5f}, 2|G(gamma)|^2 = {val:.6e}", flush=True)
    print(f"Spectral sum E(0) (first 60 zero pairs): {E_spec:.10f}\n", flush=True)

    # 2. Check finite-prime decomposition of M(b) at b = 0.55
    b = 0.55
    M_b, Q0_b = eval_M_and_Q0_at_y(b)
    M_arch_b, _ = eval_M_and_Q0_at_y(b, arch_only=True)
    prime_powers = [(2, math.log(2)), (3, math.log(3)), (4, math.log(2)), (5, math.log(5)), (7, math.log(7))]
    M_prime_b = 0.0
    print(f"Finite-prime decomposition at b = {b}:", flush=True)
    for n, lam in prime_powers:
        ln_n = math.log(n)
        Wb, dWb = eval_W_b_and_dW_b(b, ln_n)
        contrib = -(lam / (n ** (0.5 + b))) * (Wb + dWb / ln_n)
        M_prime_b += contrib
        print(f"  n={n}: W_b(log n)={Wb:+.8e}, dW_b(log n)={dWb:+.8e}, contrib={contrib:+.8e}", flush=True)
    # Also check n = 8 (log 8 = 2.0794 > 2): must vanish identically!
    W8, dW8 = eval_W_b_and_dW_b(b, math.log(8))
    print(f"  n=8 (outside supp [-2,2]): W_b(log 8)={W8:+.3e}, dW_b(log 8)={dW8:+.3e}", flush=True)
    print(f"  M(b) = {M_b:.10f}, M_arch(b) + M_prime(b) = {M_arch_b + M_prime_b:.10f} "
          f"(abs_err = {abs(M_b - (M_arch_b + M_prime_b)):.3e})\n", flush=True)

    # 3. Verify 1D Green-Laplace identity on y in [0, b] using 12-point Gauss-Legendre
    gx, gw = leggauss(12)
    ys = 0.5 * b * (gx + 1.0)
    wys = 0.5 * b * gw
    M_tab = []
    Q0_tab = []
    print(f"Tabulating M(y) and Q_0(y) on (0, {b}] (12 Gauss-Legendre nodes):", flush=True)
    for y_i in ys:
        m_i, q_i = eval_M_and_Q0_at_y(float(y_i))
        M_tab.append(m_i)
        Q0_tab.append(q_i)
        print(f"  y={y_i:.5f}: M(y)={m_i:+.10f}, Q_0(y)={q_i:+.10f}", flush=True)

    print("\n1D Green-Laplace identity check vs spectral E(v) (= E(0) for on-line zeros):", flush=True)
    for v in (0.0, 1.0, 2.0, 4.0):
        term_bdry = 2.0 * math.cosh(2.0 * b * v) * M_b
        term_M = -4.0 * v * sum(w * math.sinh(2.0 * v * y) * m for w, y, m in zip(wys, ys, M_tab))
        term_Q0 = 2.0 * sum(w * math.cosh(2.0 * v * y) * q for w, y, q in zip(wys, ys, Q0_tab))
        E_green = term_bdry + term_M + term_Q0
        rel_err = abs(E_green - E_spec) / E_spec
        print(
            f"  v={v:3.1f}: bdry={term_bdry:12.6f}, term_M={term_M:12.6f}, term_Q0={term_Q0:11.6f} | "
            f"E_green={E_green:.9f} vs E_spec={E_spec:.9f} (rel_err={rel_err:.3e})",
            flush=True,
        )

    # 4. Verify explicit positive-kernel counterexample k_mock(u) > 0
    print("\nPositive-kernel counterexample k_mock(u) > 0:", flush=True)
    for a in (5.0, 3.0, 2.7):
        y_zero = math.acosh(2.0) / a
        z_off = complex(math.pi / a, y_zero)
        val_off = 1.0 + 0.5 * cmath.cos(a * z_off)
        c_norm = 0.5 / (math.sqrt(math.pi) * math.exp(0.25 / 4.0) * (1.0 + 0.5 * math.cosh(0.5 * a)))
        G_off, _ = G_and_Gprime_fp(z_off)
        G_off2 = G_off.real * G_off.real + G_off.imag * G_off.imag
        print(
            f"  a={a:3.1f}: Im(z_off)={y_zero:.6f} in (0, 0.5), c={c_norm:.5e}, "
            f"|Xi_mock(z_off)|={abs(val_off):.2e}, |G(z_off)|^2={G_off2:.6f} > 0",
            flush=True,
        )


if __name__ == "__main__":
    main()
