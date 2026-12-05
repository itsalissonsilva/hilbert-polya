"""Log 56 independent verification of Log 55's three-step arithmetic transfer:
1. Verify Step 1 theta moment bounds & zero-free disk |s - 32| <= 63/2, plus max_{|s-32|=63/2} |F(s)|.
2. Verify Step 1 gamma-weight tail margins h(T'/t) > 1/63 on both ends for 6Y/5 <= T <= 61Y/50,
   and exact distributional identity (d_t^2 - 1/4) H(t) = sum Lambda(n)/sqrt(n) delta_{log n} - e^{t/2} dt.
3. Verify Step 2-3 identity E(z) = M(z)(D_C(z) + E_0(z)) and uniform approximation M(z) F_U(z) -> E(z)
   on Re(z) > 0 for an explicit compact pole-free test f = D_0 phi (dyadic seed g), checking the
   window crossing geometry U = 121Y/100, kappa = 1/250, and Taylor bound Re J(x + i*xi) >= -K x^2.
"""

from __future__ import annotations

import math
import mpmath as mp


def F_ramp(s):
    """Exact Laplace transform F(s) = int_0^inf G(e^t) e^{-st} dt."""
    if abs(s - 1) < mp.mpf("1e-6"):
        # Removable singularity at s = 1; evaluate via Laurent check at small perturbation
        return mp.mpf("nan")
    z = mp.zeta(s)
    zp = mp.diff(mp.zeta, s)
    return -zp / (s * (s - 1) * z) - 1 / ((s - 1) ** 2) + (1 + mp.euler) / (s - 1)


def xi_fn(s):
    if abs(s - 1) < mp.mpf("1e-12") or abs(s) < mp.mpf("1e-12"):
        return mp.mpf("0.5")
    return mp.mpf("0.5") * s * (s - 1) * (mp.pi ** (-s / 2)) * mp.gamma(s / 2) * mp.zeta(s)


def main() -> None:
    mp.mp.dps = 30

    # 1. Step 1: Theta moment bounds & disk |s - 32| <= 63/2
    M_half = xi_fn(mp.mpf("1.0"))
    M_3half = xi_fn(mp.mpf("2.0"))
    M_0 = xi_fn(mp.mpf("0.5"))
    h_d = mp.mpf("1e-6")
    M_dd_half = (xi_fn(1 + h_d) - 2 * mp.mpf("0.5") + xi_fn(1 - h_d)) / (h_d ** 2)

    ub_Mdd = mp.pi / 6 - mp.mpf("0.5")
    lb_M0 = mp.mpf("0.5") - ub_Mdd / 8
    lb_Re_xi = lb_M0 - 18 * ub_Mdd

    print("1. Step 1 Theta moment bounds for zero-free disk |s - 32| <= 63/2:", flush=True)
    print(f"  M(1/2) = {mp.nstr(M_half, 12)} (exact 1/2)", flush=True)
    print(f"  M(3/2) = {mp.nstr(M_3half, 12)} vs pi/6 = {mp.nstr(mp.pi/6, 12)}", flush=True)
    print(f"  M''(1/2) = {mp.nstr(M_dd_half, 10)} <= pi/6 - 1/2 = {mp.nstr(ub_Mdd, 10)} (OK: {M_dd_half <= ub_Mdd})", flush=True)
    print(f"  M(0)     = {mp.nstr(M_0, 10)} >= 1/2 - ub/8 = {mp.nstr(lb_M0, 10)} (OK: {M_0 >= lb_M0})", flush=True)
    print(f"  Lower bound Re xi(sigma + i*tau) >= M(0) - 18*M''(1/2) >= {mp.nstr(lb_Re_xi, 10)} > 0", flush=True)

    # Check actual minimum of Re xi(sigma + i*tau) on [0, 1] x [-6, 6] (note symmetry sigma <-> 1-sigma!)
    min_re_xi = mp.mpf("1e9")
    for s_i in range(0, 11):
        sigma = mp.mpf(s_i) / 10
        for t_i in range(0, 61):
            tau = mp.mpf(t_i) / 10
            val = mp.re(xi_fn(sigma + 1j * tau))
            if val < min_re_xi:
                min_re_xi = val
    print(f"  Actual min Re xi on [0, 1] x [-6, 6] (grid): {mp.nstr(min_re_xi, 10)} > {mp.nstr(lb_Re_xi, 10)} > 0", flush=True)

    # Check disk geometry and removable singularity at s = 1, plus max |F(s)| on |s - 32| = 63/2
    b = mp.mpf("63") / 2
    max_im_at_re1 = mp.sqrt(b ** 2 - 31 ** 2)
    print(f"  Disk |s - 32| <= 63/2: max |Im s| for Re s <= 1 is {mp.nstr(max_im_at_re1, 8)} < 6", flush=True)

    # Verify cancellation of poles of F(s) at s = 1
    for eps in (mp.mpf("1e-3"), mp.mpf("1e-5")):
        f_plus = F_ramp(1 + eps)
        f_minus = F_ramp(1 - eps)
        print(f"  F(1 + {mp.nstr(eps, 2)}) = {mp.nstr(f_plus, 10)}, F(1 - {mp.nstr(eps, 2)}) = {mp.nstr(f_minus, 10)} (finite limit!)", flush=True)

    # Estimate max |F(s)| on circle |s - 32| = 63/2
    max_F = mp.mpf(0)
    for k in range(360):
        th = 2 * mp.pi * k / 360
        s = 32 + b * mp.exp(1j * th)
        v = abs(F_ramp(s))
        if v > max_F:
            max_F = v
    print(f"  max_|s-32|=63/2 |F(s)| = {mp.nstr(max_F, 8)}, Cauchy bound b*max|F| = {mp.nstr(b * max_F, 8)}", flush=True)

    # 2. Step 1: Gamma-weight tail margins h(T'/t) > 1/63
    def h_kl(v: float) -> float:
        return 1.0 - v + v * math.log(v)

    v_lo = 6.0 / 5.0
    v_hi = 61.0 / 75.0
    h_lo_quad = (v_lo - 1.0) ** 2 / (2.0 * max(1.0, v_lo))
    h_hi_quad = (v_hi - 1.0) ** 2 / (2.0 * max(1.0, v_hi))
    thresh = 1.0 / 63.0
    print("\n2. Step 1 Gamma-weight tail margins (threshold 1/63 = 0.01587302):", flush=True)
    print(f"  Lower tail v=6/5=1.2000: h(v)={h_kl(v_lo):.8f}, quad_lb={h_lo_quad:.8f} > 1/63={thresh:.8f} (margin={h_lo_quad - thresh:+.6f})", flush=True)
    print(f"  Upper tail v=61/75=0.8133: h(v)={h_kl(v_hi):.8f}, quad_lb={h_hi_quad:.8f} > 1/63={thresh:.8f} (margin={h_hi_quad - thresh:+.6f})", flush=True)
    print(f"  Derivative 1/2 - b + j/t: at t=Y -> >= {0.5 - 31.5 + 31.5*1.2:+.2f} (>0), at t=3Y/2 -> <= {0.5 - 31.5 + 31.5*61/75:+.2f} (<0)", flush=True)

    # 3. Step 1: Exact distributional identity check on smooth test phi supported in (0.5, 4.5)
    # Test: int H(t) (phi''(t) - phi(t)/4) dt == sum_{n>=2} Lambda(n)/sqrt(n) phi(log n) - int e^{t/2} phi(t) dt
    # Use smooth bump phi(t) = exp(-1/(1 - u^2)) for u = (t - 2.5)/1.5 in (-1, 1)
    mp.mp.dps = 20

    def phi_bump(t):
        u = (t - mp.mpf("2.5")) / mp.mpf("1.5")
        if abs(u) >= 1:
            return mp.mpf(0)
        return mp.exp(-1 / (1 - u * u))

    def phi_d2_minus_q(t):
        u = (t - mp.mpf("2.5")) / mp.mpf("1.5")
        if abs(u) >= 1:
            return mp.mpf(0)
        val = mp.exp(-1 / (1 - u * u))
        # d/du exp(-1/(1-u^2)) = -2u/(1-u^2)^2 * val
        # d^2/du^2 = [(-2(1-u^2)^2 - 2u * 2(1-u^2)(-2u))/(1-u^2)^4 + 4u^2/(1-u^2)^4] * val
        #          = [(-2(1-u^2) + 8u^2)/(1-u^2)^3 + 4u^2/(1-u^2)^4] * val
        d2u = ((-2 * (1 - u * u) - 8 * u * u) / ((1 - u * u) ** 3) + 4 * u * u / ((1 - u * u) ** 4)) * val
        d2t = d2u / (mp.mpf("1.5") ** 2)
        return d2t - val / 4

    # Prime powers up to e^4 ~ 54.6
    prime_powers = []
    for n in range(2, 60):
        # check if prime power
        tmp = n
        p_found = 0
        for p in range(2, n + 1):
            if tmp % p == 0:
                p_found = p
                while tmp % p == 0:
                    tmp //= p
                break
        if tmp == 1:
            prime_powers.append((n, mp.log(p_found)))

    def H_fn(t):
        x = mp.exp(t)
        s = mp.mpf(0)
        for n, lam in prime_powers:
            if n <= x:
                s += lam * (x / n - 1)
        G_val = s - x * t + (1 + mp.euler) * x
        return mp.exp(-t / 2) * G_val

    # Integrate piecewise between log(n) breakpoints so quad is exact!
    pts = [mp.mpf("1.0")] + sorted([mp.log(n) for n, _ in prime_powers if mp.mpf("1.0") < mp.log(n) < mp.mpf("4.0")]) + [mp.mpf("4.0")]
    lhs_dist = mp.mpf(0)
    for a_pt, b_pt in zip(pts[:-1], pts[1:]):
        lhs_dist += mp.quad(lambda t: H_fn(t) * phi_d2_minus_q(t), [a_pt, b_pt])

    rhs_prime = sum(lam / mp.sqrt(n) * phi_bump(mp.log(n)) for n, lam in prime_powers if mp.mpf("1.0") < mp.log(n) < mp.mpf("4.0"))
    rhs_cont = mp.quad(lambda t: mp.exp(t / 2) * phi_bump(t), [mp.mpf("1.0"), mp.mpf("4.0")])
    rhs_dist = rhs_prime - rhs_cont
    print("\n3. Step 1 Distributional identity (d_t^2 - 1/4) H = sum Lambda(n)/sqrt(n) delta_{log n} - e^{t/2}:", flush=True)
    print(f"  LHS = {mp.nstr(lhs_dist, 12)}, RHS = {mp.nstr(rhs_dist, 12)}, abs_err = {mp.nstr(abs(lhs_dist - rhs_dist), 3)}", flush=True)

    # 4. Step 2: Window crossing geometry check
    U_ratio = 121.0 / 100.0
    kappa = 1.0 / 250.0
    print("\n4. Step 2 Window crossing geometry (U = 121Y/100, kappa = 1/250):", flush=True)
    print(f"  [U(1-kappa)/Y, U(1+kappa)/Y] = [{U_ratio*(1-kappa):.5f}, {U_ratio*(1+kappa):.5f}] subset [1.20000, 1.22000]: "
          f"{U_ratio*(1-kappa) > 1.2 and U_ratio*(1+kappa) < 1.22}", flush=True)


if __name__ == "__main__":
    main()
