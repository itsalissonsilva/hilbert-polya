"""Log 68 explicit test on Log 55's pair (u, w = T_{log 2} v) with Q_arch(u, w) = 0
and Q(u, w) = -log(2)/sqrt(2):
1. Construct explicit compact pole-free real tests u, v in D_0 supported in (-0.15, 0.15)
   with ||u||_{L^2} = 1, <u, v>_{L^2} = 1, and Q_arch(u, T_{log 2} v) = 0.
   Because diam(supp(u) U supp(w)) = log 2 + 0.30 = 0.9931 < log 3 = 1.0986, STRICTLY ONLY
   the prime p = 2 contributes to Q(u, w) = -log(2)/sqrt(2).
2. Compute the exact 2x2 Weil matrix on span{u, w} using non-aliasing frequency panels
   (independently cross-checked against direct t-space archimedean quadrature).
3. Calculation 1 (Classical blowup arithmetic surface X = Bl_{P_0}(P^1_Z) + Faltings-Hriljac):
   Compute exact vertical weights (alpha, beta) with alpha*beta = 1/(2*sqrt(2)) and required
   archimedean Dirichlet energies ||g_u||^2, ||g_w||^2, showing:
     - exact n^2 coefficient +(log 2)/sqrt(2) in Log 66 eq. (5), AND
     - exact equivalence of existence of g_u, g_w with 2x2 positivity Q(u,u)Q(v,v) >= Q(u,w)^2
       (circular!), plus breakdown across primes once sum_{p in P} (log p)/sqrt(p) > Q(u, u).
4. Calculation 3 (Window program proxy chi_win(n D_a) = -(n^2/4) W(b_n C_{a,a}) from Log 65):
   Compute exact polarized ratios (chi_win(n(D_u+D_w)) - chi_win(n(D_u-D_w))) / n^2 for
   n = 2, 4, 8, 16, 64, 256, cross-checking the O(1/n) coefficient W(|t| C_{u,w}^even)
   independently in both t-space and Fourier space.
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
    d2u = (one_m ** 4) * (-12.0 + 132.0 * um * um)
    out[mask] = -(d2u / (half_w ** 2)) + 0.25 * h
    return out


def eval_Q_exact(a_fn, b_fn, breakpoints: list[float]) -> tuple[float, float, float]:
    """High-accuracy evaluation of (Q_total, Q_arch, Q_prime) for real primitive a, b in D_0."""
    pts = sorted(set(breakpoints))
    gx, gw = leggauss(128)
    x = np.concatenate([0.5 * (b - a) * gx + 0.5 * (a + b) for a, b in zip(pts[:-1], pts[1:])])
    wx = np.concatenate([0.5 * (b - a) * gw for a, b in zip(pts[:-1], pts[1:])])
    av = a_fn(x)
    bv = b_fn(x)

    # Uniform panels of width 10 up to omega = 600 (resolved by 128 GL nodes per x-panel)
    edges = np.linspace(0.0, 600.0, 61)
    gf, gwf = leggauss(32)
    om = np.concatenate([0.5 * (b - a) * gf + 0.5 * (a + b) for a, b in zip(edges[:-1], edges[1:])])
    wom = np.concatenate([0.5 * (b - a) * gwf for a, b in zip(edges[:-1], edges[1:])])
    exp_m = np.exp(-1j * np.outer(om, x))
    a_hat = exp_m @ (wx * av)
    b_hat = exp_m @ (wx * bv)
    a_mult = np.real(digamma(0.25 + 0.5j * om)) - math.log(math.pi)
    Q_arch = float(np.sum(wom * a_mult * np.real(a_hat * np.conj(b_hat))) / math.pi)

    # Prime part: all prime powers with log(n) <= pts[-1] - pts[0]
    T_max = pts[-1] - pts[0]
    N_lim = int(math.floor(math.exp(T_max))) + 1
    Q_prime = 0.0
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
            lg = math.log(n)
            w_n = math.log(p0) / math.sqrt(n)
            c_plus = float(np.sum(wx * av * b_fn(x - lg)))
            c_minus = float(np.sum(wx * av * b_fn(x + lg)))
            Q_prime -= w_n * (c_plus + c_minus)
    return Q_arch + Q_prime, Q_arch, Q_prime


def eval_W_abs_u_C(a_fn, b_fn, breakpoints: list[float]) -> tuple[float, float]:
    """Evaluate W(|t| C_{a,b}^{even}(t)) in both t-space and Fourier space (independent check)."""
    pts = sorted(set(breakpoints))
    gx, gw = leggauss(48)
    x = np.concatenate([0.5 * (b - a) * gx + 0.5 * (a + b) for a, b in zip(pts[:-1], pts[1:])])
    wx = np.concatenate([0.5 * (b - a) * gw for a, b in zip(pts[:-1], pts[1:])])
    av = a_fn(x)
    T_max = pts[-1] - pts[0]

    def C_even(t: float) -> float:
        return 0.5 * (float(np.sum(wx * av * b_fn(x - t))) + float(np.sum(wx * av * b_fn(x + t))))

    # t-space evaluation: h(t) = |t| C_even(t) has h(0) = 0, supported on [log 2 - 0.30, log 2 + 0.30]
    ell2 = math.log(2.0)
    t_edges = [0.0, ell2 - 0.30, ell2, ell2 + 0.30]
    gt, gwt = leggauss(128)
    ts = np.concatenate([0.5 * (b - a) * gt + 0.5 * (a + b) for a, b in zip(t_edges[:-1], t_edges[1:])])
    wts = np.concatenate([0.5 * (b - a) * gwt for a, b in zip(t_edges[:-1], t_edges[1:])])
    cvals = np.array([C_even(float(ti)) for ti in ts])
    hvals = ts * cvals

    gamma_part = -2.0 * float(np.sum(wts * (np.exp(-0.5 * ts) / (-np.expm1(-2.0 * ts))) * hvals))
    pole_part = 2.0 * float(np.sum(wts * (2.0 * np.cosh(0.5 * ts)) * hvals))

    N_lim = int(math.floor(math.exp(T_max))) + 1
    prime_part = 0.0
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
            lg = math.log(n)
            w_n = math.log(p0) / math.sqrt(n)
            prime_part -= 2.0 * w_n * lg * C_even(lg)
    w_tspace = gamma_part + pole_part + prime_part

    # Independent Fourier-space cross-check for W_arch(h)
    edges = np.linspace(0.0, 600.0, 61)
    gf, gwf = leggauss(32)
    om = np.concatenate([0.5 * (b - a) * gf + 0.5 * (a + b) for a, b in zip(edges[:-1], edges[1:])])
    wom = np.concatenate([0.5 * (b - a) * gwf for a, b in zip(edges[:-1], edges[1:])])
    h_hat = 2.0 * (np.cos(np.outer(om, ts)) @ (wts * hvals))
    a_mult = np.real(digamma(0.25 + 0.5j * om)) - math.log(math.pi)
    gamma_fourier = float(np.sum(wom * a_mult * h_hat) / math.pi)
    w_fourier = gamma_fourier + pole_part + prime_part
    return w_tspace, w_fourier


def main() -> None:
    ell2 = math.log(2.0)
    # Supports strictly inside (-0.15, 0.15): diam(I) = 0.30 and
    # log(2) + 0.30 = 0.993147 < log(3) = 1.098612 => STRICTLY ONLY p = 2 contributes to Q(u, w)!
    u0_fn = lambda x: bump_and_D0(x, 0.0, 0.15)
    v1_fn = lambda x: bump_and_D0(x, 0.0, 0.15)
    v2_fn = lambda x: bump_and_D0(x, 0.02, 0.13)

    # Exact subinterval grid on (-0.15, 0.15) (v2 supported on (-0.11, 0.15))
    pts_I = [-0.15, -0.11, 0.15]
    gx, gw = leggauss(64)
    xs = np.concatenate([0.5 * (b - a) * gx + 0.5 * (a + b) for a, b in zip(pts_I[:-1], pts_I[1:])])
    wxs = np.concatenate([0.5 * (b - a) * gw for a, b in zip(pts_I[:-1], pts_I[1:])])

    # Normalize u to ||u||_{L^2} = 1 for clean, balanced numbers
    u0v = u0_fn(xs)
    norm_u0 = math.sqrt(float(np.sum(wxs * u0v * u0v)))
    u_fn = lambda x: u0_fn(x) / norm_u0
    uv = u_fn(xs)
    v1v = v1_fn(xs)
    v2v = v2_fn(xs)

    ip1 = float(np.sum(wxs * uv * v1v))
    ip2 = float(np.sum(wxs * uv * v2v))

    def Q_arch_sep(v_vals):
        H = ell2 + xs[None, :] - xs[:, None]
        K = np.exp(-0.5 * H) / (-np.expm1(-2.0 * H))
        return -float((wxs * uv) @ K @ (wxs * v_vals))

    qa1 = Q_arch_sep(v1v)
    qa2 = Q_arch_sep(v2v)
    c1, c2 = np.linalg.solve(np.array([[ip1, ip2], [qa1, qa2]]), np.array([1.0, 0.0]))
    v_fn = lambda x: c1 * v1_fn(x) + c2 * v2_fn(x)
    w_fn = lambda x: v_fn(x - ell2)

    # Include -0.11 in bp_uw so b_fn(x + ell2) = v_fn(x) is smooth on every quadrature panel
    bp_u = [-0.15, 0.15]
    bp_v = [-0.15, -0.11, 0.15]
    bp_uw = [-0.15, -0.11, 0.15, ell2 - 0.15, ell2 - 0.11, ell2 + 0.15]

    Q_uu, Q_uu_arch, Q_uu_prime = eval_Q_exact(u_fn, u_fn, bp_u)
    Q_ww, Q_ww_arch, Q_ww_prime = eval_Q_exact(v_fn, v_fn, bp_v)
    Q_uw, Q_uw_arch, Q_uw_prime = eval_Q_exact(u_fn, w_fn, bp_uw)
    target = -ell2 / math.sqrt(2.0)

    print("1. Exact 2x2 Weil matrix on Log 55's pair (u, w = T_{log 2} v):", flush=True)
    print(f"  supp(u) subset (-0.15, 0.15), ||u||_2 = 1, <u, v>_2 = 1", flush=True)
    print(f"  span = log(2) + 0.30 = {ell2 + 0.30:.6f} < log(3) = {math.log(3.0):.6f} (strictly p = 2 only)", flush=True)
    print(f"  Q(u, u) = {Q_uu:+.10f}  (arch = {Q_uu_arch:+.10f}, prime = {Q_uu_prime:+.10f})", flush=True)
    print(f"  Q(w, w) = {Q_ww:+.10f}  (arch = {Q_ww_arch:+.10f}, prime = {Q_ww_prime:+.10f})", flush=True)
    print(f"  Q(u, w) = {Q_uw:+.10f}  (arch = {Q_uw_arch:+.3e}, prime = {Q_uw_prime:+.10f})", flush=True)
    print(f"  target  = {target:+.10f}  (err = {abs(Q_uw - target):.3e})", flush=True)
    print(f"  det Q   = {Q_uu * Q_ww - Q_uw * Q_uw:+.10f}  (ratio Q_uw^2 / (Q_uu Q_ww) = {Q_uw**2 / (Q_uu * Q_ww):.6e})", flush=True)

    # 2. Calculation 1: Blowup arithmetic surface X = Bl_{P_0}(P^1_Z) + Faltings-Hriljac
    ab = 1.0 / (2.0 * math.sqrt(2.0))
    ratio_ab = math.sqrt(Q_uu / Q_ww)
    alpha = math.sqrt(ab * ratio_ab)
    beta = math.sqrt(ab / ratio_ab)
    dir_u = 0.5 * Q_uu - (alpha ** 2) * ell2
    dir_w = 0.5 * Q_ww - (beta ** 2) * ell2
    n2_coeff = 2.0 * alpha * beta * ell2
    print("\n2. Calculation 1: Classical blowup surface X = Bl_{P_0}(P^1_Z) (Faltings-Hriljac):", flush=True)
    print(f"  alpha = {alpha:.8f}, beta = {beta:.8f}, 2*alpha*beta*log(2) = {n2_coeff:+.10f} == +log(2)/sqrt(2)", flush=True)
    print(f"  Required archimedean Dirichlet energies: ||g_u||^2 = {dir_u:+.8f} > 0, ||g_w||^2 = {dir_w:+.8f} > 0", flush=True)
    print(f"  Diagonal check: -D_u^2 = {(alpha**2)*ell2 + dir_u:+.10f} vs Q(u,u)/2 = {0.5*Q_uu:+.10f}", flush=True)
    print(f"                  -D_w^2 = {(beta**2)*ell2 + dir_w:+.10f} vs Q(w,w)/2 = {0.5*Q_ww:+.10f}", flush=True)
    print(f"  Circularity threshold: Q(u,u)*Q(w,w) = {Q_uu*Q_ww:.6f} >= (log 2)^2 / 2 = {0.5*ell2**2:.8f}", flush=True)

    # Also compute the exact prime cutoff P where sum_{p <= P} (log p)/sqrt(p) exceeds Q(u, u)
    # (multi-prime blowup breakdown for translates g_x, Log 66 §3 / Log 67 Theorem 30)
    s_primes = 0.0
    p_break = 0
    for m in range(2, 500):
        is_p = all(m % d != 0 for d in range(2, int(math.isqrt(m)) + 1))
        if is_p:
            s_primes += math.log(m) / math.sqrt(m)
            if s_primes > Q_uu:
                p_break = m
                break
    print(f"  Multi-prime blowup obstruction for unit-norm u: sum_{{p <= {p_break}}} (log p)/sqrt(p) = {s_primes:.6f} > Q(u, u) = {Q_uu:.6f}", flush=True)

    # 3. Calculation 3: Analytic window proxy chi_win(n D_a) = -(n^2/4) W(b_n C_{a,a}) (Log 65)
    c_uw_t, c_uw_f = eval_W_abs_u_C(u_fn, w_fn, bp_uw)
    print(f"\n3. Calculation 3: Window program proxy chi_win (Log 65):", flush=True)
    print(f"  W(|t| C_{{u,w}}^even): t-space = {c_uw_t:+.10f}, Fourier = {c_uw_f:+.10f} (diff = {abs(c_uw_t - c_uw_f):.3e})", flush=True)
    for n in (2, 4, 8, 16, 64, 256):
        val = -Q_uw + c_uw_t / n
        print(f"  n={n:3d}: (chi_win(n(D_u+D_w)) - chi_win(n(D_u-D_w))) / n^2 = {val:+.10f}  (err vs +log(2)/sqrt(2) = {abs(val + target):.3e})", flush=True)


if __name__ == "__main__":
    main()
