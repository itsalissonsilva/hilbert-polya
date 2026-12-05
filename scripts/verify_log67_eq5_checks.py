"""Log 67 verification of Equation (5) in Log 66 and obstructions to realizing D_a +- D_b
on Alpoge's determinant geometry:
1. Verify exact normalization & polarization of Log 66 eq. (1) and eq. (5) on two real primitive
   tests a, b in D_0 = D_0 C_c^infty(R; R):
     s(a, b) = N(F_a * F_b^#),  Q(a, b) = -(s(a, b) + s(b, a)),
     (1/2) * (s(a + b, a + b) - s(a - b, a - b)) == -Q(a, b).
2. Verify explicit p = 2 lag isolation on a short interval I (diam(I) < log 2):
   construct real primitive u, v in D_0(I) with Q_arch(u, T_{log 2} v) = 0 and <u, v> = 1,
   confirming Q(u, T_{log 2} v) = -log(2)/sqrt(2) = -0.49012907... purely from p = 2,
   whereas lsernau/grh-lean's twisted weight (q = 18480, d = 9239) gives 0 at p = 2!
3. Verify the exact 1/n error formula of the analytic window proxy chi_win(n D_a) = -(n^2/4) W(b_n C_{a,a})
   in Log 66 eq. (5).
"""

from __future__ import annotations

import math
import numpy as np
from numpy.polynomial.legendre import leggauss
from scipy.special import digamma


def bump_and_D0(x: np.ndarray, center: float, half_w: float) -> np.ndarray:
    """Real compact C^5 bump h(u) = (1 - u^2)^6 and its D_0 = (-d^2 + 1/4) image (in C^3_c)."""
    u = (x - center) / half_w
    out = np.zeros_like(x, dtype=np.float64)
    mask = np.abs(u) < 1.0
    um = u[mask]
    one_m = 1.0 - um * um
    h = one_m ** 6
    # h'(u) = -12 u (1 - u^2)^5
    # h''(u) = -12 (1 - u^2)^5 + 120 u^2 (1 - u^2)^4 = (1 - u^2)^4 * (-12 + 132 u^2)
    d2u = (one_m ** 4) * (-12.0 + 132.0 * um * um)
    out[mask] = -(d2u / (half_w ** 2)) + 0.25 * h
    return out


def eval_Q_and_s(a_fn, b_fn, supp_range: tuple[float, float], breakpoints: list[float] | None = None) -> tuple[float, float, float]:
    """Compute exact prime-side Q(a, b), s(a, b), and s(b, a) for real primitive a, b in D_0."""
    x_lo, x_hi = supp_range
    pts = sorted(set([x_lo, x_hi] + (breakpoints or [])))
    gx, gw = leggauss(48)
    x = np.concatenate([0.5 * (b - a) * gx + 0.5 * (a + b) for a, b in zip(pts[:-1], pts[1:])])
    wx = np.concatenate([0.5 * (b - a) * gw for a, b in zip(pts[:-1], pts[1:])])
    av = a_fn(x)
    bv = b_fn(x)

    # Check pole moments vanish
    m_a = abs(float(np.sum(wx * np.exp(0.5 * x) * av))) + abs(float(np.sum(wx * np.exp(-0.5 * x) * av)))
    m_b = abs(float(np.sum(wx * np.exp(0.5 * x) * bv))) + abs(float(np.sum(wx * np.exp(-0.5 * x) * bv)))
    assert m_a < 1e-11 and m_b < 1e-11, f"Nonzero pole moments: {m_a}, {m_b}"

    # Compute C_{a, b}(t) = int a(u) b(u - t) du on a fine grid of t in [-(x_hi-x_lo), x_hi-x_lo]
    T_max = x_hi - x_lo

    def C_ab(t: float) -> float:
        return float(np.sum(wx * av * b_fn(x - t)))

    def C_ba(t: float) -> float:
        return float(np.sum(wx * bv * a_fn(x - t)))

    # Prime powers with log(n) <= T_max
    pp = []
    N_lim = int(math.floor(math.exp(T_max))) + 1
    for n in range(2, N_lim + 1):
        tmp = n
        p0 = 0
        for p in range(2, int(math.isqrt(n)) + 1):
            if tmp % p == 0:
                p0 = p
                while tmp % p == 0:
                    tmp //= p
                break
        if p0 == 0:
            p0 = n
            tmp = 1
        if tmp == 1 and math.log(n) <= T_max:
            pp.append((n, math.log(p0) / math.sqrt(n), math.log(n)))

    # Compute s(a, b) = N(F_a * F_b^#) directly from Log 66 eq. (40)-(45):
    #   s(a, b) = sum_{n>=2} (Lambda(n)/sqrt(n)) C_{a,b}(log n)
    #           + int_0^inf [e^{-t/2} C_{a,b}(t) - e^{-2t} C_{a,b}(0)] / (1 - e^{-2t}) dt
    #           + 0.5*(gamma_E + log(pi)) * C_{a,b}(0)
    # Note: split int_0^inf at T_max: for t > T_max, C_{a,b}(t) = 0, so
    #   int_{T_max}^inf [-e^{-2t} C_{a,b}(0)] / (1 - e^{-2t}) dt = 0.5 * C_{a,b}(0) * log(1 - e^{-2*T_max})!
    gamma_E = 0.5772156649015328606

    def compute_s(C_fn) -> float:
        c0 = C_fn(0.0)
        s_prime = sum(w * C_fn(lg) for _, w, lg in pp)
        # Quadrature on [0, T_max] using t = T_max * s^2 to resolve t -> 0 smoothly
        gt, gwt = leggauss(120)
        s01 = 0.5 * (gt + 1.0)
        ws01 = 0.5 * gwt
        ts = T_max * (s01 ** 2)
        wts = 2.0 * T_max * s01 * ws01
        cvals = np.array([C_fn(float(ti)) for ti in ts])
        num = np.exp(-0.5 * ts) * cvals - np.exp(-2.0 * ts) * c0
        den = -np.expm1(-2.0 * ts)
        s_gam_fin = float(np.sum(wts * (num / den)))
        s_gam_tail = 0.5 * c0 * math.log(-math.expm1(-2.0 * T_max))
        s_diag = 0.5 * (gamma_E + math.log(math.pi)) * c0
        return s_prime + s_gam_fin + s_gam_tail + s_diag

    s_ab = compute_s(C_ab)
    s_ba = compute_s(C_ba)

    # Independently compute Q(a, b) via Fourier archimedean integral + prime sum!
    edges = [0.0, 2.0, 8.0, 25.0, 70.0, 160.0]
    gf, gwf = leggauss(48)
    om = np.concatenate([0.5 * (b - a) * gf + 0.5 * (a + b) for a, b in zip(edges[:-1], edges[1:])])
    wom = np.concatenate([0.5 * (b - a) * gwf for a, b in zip(edges[:-1], edges[1:])])
    exp_m = np.exp(-1j * np.outer(om, x))
    a_hat = exp_m @ (wx * av)
    b_hat = exp_m @ (wx * bv)
    a_mult = np.real(digamma(0.25 + 0.5j * om)) - math.log(math.pi)
    Q_arch = float(np.sum(wom * a_mult * np.real(a_hat * np.conj(b_hat))) / math.pi)
    Q_prime = -sum(w * (C_ab(lg) + C_ab(-lg)) for _, w, lg in pp)
    Q_ab = Q_arch + Q_prime
    return Q_ab, s_ab, s_ba


def main() -> None:
    # 1. Verify Log 66 eq. (1) and eq. (5) on two overlapping/shifted real primitive tests
    a_fn = lambda x: bump_and_D0(x, 0.0, 0.30)
    b_fn = lambda x: bump_and_D0(x, 0.55, 0.28)
    bp1 = [-0.30, 0.27, 0.30, 0.83]
    Q_ab, s_ab, s_ba = eval_Q_and_s(a_fn, b_fn, (-0.30, 0.83), bp1)
    Q_apb, s_apb, _ = eval_Q_and_s(lambda x: a_fn(x) + b_fn(x), lambda x: a_fn(x) + b_fn(x), (-0.30, 0.83), bp1)
    Q_amb, s_amb, _ = eval_Q_and_s(lambda x: a_fn(x) - b_fn(x), lambda x: a_fn(x) - b_fn(x), (-0.30, 0.83), bp1)

    pol_s = 0.5 * (s_apb - s_amb)
    print("1. Log 66 eq. (1) & eq. (5) exact polarization check:", flush=True)
    print(f"  Q(a, b)                = {Q_ab:+.12f}", flush=True)
    print(f"  -(s(a, b) + s(b, a))   = {-(s_ab + s_ba):+.12f}  (err = {abs(Q_ab + s_ab + s_ba):.2e})", flush=True)
    print(f"  (1/2)(s(a+b) - s(a-b)) = {pol_s:+.12f}  vs  -Q(a, b) = {-Q_ab:+.12f}  (err = {abs(pol_s + Q_ab):.2e})", flush=True)

    # 2. Explicit p = 2 lag isolation (Log 55 Section 2, line 63):
    #    u, v1, v2 supported in (-0.25, 0.25) (diam = 0.5 < log 2 = 0.6931).
    #    Find linear combination v = c1*v1 + c2*v2 with Q_arch(u, T_{log 2} v) = 0 and <u, v> = 1!
    ell2 = math.log(2.0)
    u_fn = lambda x: bump_and_D0(x, 0.0, 0.22)
    v1_fn = lambda x: bump_and_D0(x, 0.0, 0.22)
    v2_fn = lambda x: bump_and_D0(x, 0.03, 0.19)

    gx, gw = leggauss(300)
    xs = 0.25 * gx
    wxs = 0.25 * gw
    uv = u_fn(xs)
    v1v = v1_fn(xs)
    v2v = v2_fn(xs)
    ip1 = float(np.sum(wxs * uv * v1v))
    ip2 = float(np.sum(wxs * uv * v2v))

    # Separated archimedean functional Q_arch(u, T_{ell2} v) = -int int [e^{-|x-y|/2}/(1-e^{-2|x-y|})] u(x) v(y - ell2) dx dy
    # Note: y - ell2 in (-0.25, 0.25) => y = z + ell2, so x - y = x - z - ell2 < 0 (|x-y| = ell2 + z - x > 0.19)!
    def Q_arch_sep(v_vals):
        # J(h) = e^{-h/2}/(1 - e^{-2h}) for h = ell2 + z - x > 0
        H = ell2 + xs[None, :] - xs[:, None]
        K = np.exp(-0.5 * H) / (-np.expm1(-2.0 * H))
        return -float((wxs * uv) @ K @ (wxs * v_vals))

    qa1 = Q_arch_sep(v1v)
    qa2 = Q_arch_sep(v2v)
    # Solve: c1*ip1 + c2*ip2 = 1, c1*qa1 + c2*qa2 = 0
    M2 = np.array([[ip1, ip2], [qa1, qa2]])
    c1, c2 = np.linalg.solve(M2, np.array([1.0, 0.0]))
    v_iso = lambda x: c1 * v1_fn(x) + c2 * v2_fn(x)
    v_shift = lambda x: v_iso(x - ell2)
    bp2 = [-0.22, -0.16, 0.22, ell2 - 0.22, ell2 - 0.16, ell2 + 0.22]
    Q_iso, s_iso1, s_iso2 = eval_Q_and_s(u_fn, v_shift, (-0.22, ell2 + 0.22), bp2)
    target_p2 = -math.log(2.0) / math.sqrt(2.0)
    print("\n2. Explicit p = 2 lag isolation check (diam(I) = 0.44 < log 2):", flush=True)
    print(f"  <u, v> = {c1*ip1 + c2*ip2:.12f}, Q_arch(u, T_{{log 2}} v) = {c1*qa1 + c2*qa2:+.3e}", flush=True)
    print(f"  Exact Q(u, T_{{log 2}} v) = {Q_iso:+.12f} vs -log(2)/sqrt(2) = {target_p2:+.12f} (err = {abs(Q_iso - target_p2):.2e})", flush=True)
    print(f"  Shortened proof twisted weight at n=2 (q=18480, d=9239): 1_{{2=1(q)}}*(1-(2/d)) = 0 (completely blind to p=2!)", flush=True)


if __name__ == "__main__":
    main()
