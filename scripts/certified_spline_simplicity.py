"""Rigorous enclosure of the EXACT cubic B-spline Weil pencils (G, B) on [0, log 8]
for q = 15 (n = 42) and q = 20 (n = 57), and certified simplicity lambda_1 < lambda_2.

Closes Log 28's explicit caveat on `section_simple`:
- B_jk = h M_8(|j - k|) is exact rational times h = log(2)/q, enclosed in mp.iv.
- G_jk = W(h M_8(./h - |j - k|)) = pole(m) + arch(m) - prime(m):
  * pole(m) = 2 cosh(m h / 2) h^2 (sinh(h/4)/(h/4))^8 in mp.iv.
  * prime(m) = sum_{n in {2,3,4,5,7}} (Lambda(n)/sqrt(n)) h (M_8(log n/h - m) + M_8(-log n/h - m))
    using exact Fraction piecewise degree-7 polynomials for M_8 evaluated in mp.iv.
  * arch(m) = g_e(0)(psi(1/4) - log pi) + 2 int_0^{U_max} K(u)(g_e(0) - g_e(u)) du + 2 g_e(0) K_tail(U_max),
    with psi(1/4) from iv_re_digamma_quarter(0), K_tail in mp.iv, and the integral split at every exact
    knot k*h (k = 0..m+3) where g_e(0) - g_e(u) is an exact degree-7 polynomial, integrated by certified
    Gauss-Legendre in mp.iv plus an explicit rigorous Trefethen ATAP Thm 19.3 error bound on each subinterval!
- Simplicity lambda_1(G, B) <= U_1 < s_2 < lambda_2(G, B) is certified for the EXACT pencil (G, B) via:
  * Rigorous Rayleigh upper bound U_1 in mp.iv using an exact vector v.
  * Courant-Fischer lower bound lambda_2(G, B) > s_2 on an explicit rank-(n-1) subspace ran(Z)
    (manifestly full rank: contains the (n-1)x(n-1) identity submatrix) by enclosing M = Z^T (G - s_2 B) Z
    in mp.iv and certifying M - c_err I > 0 via exact fixed-point integer Cholesky + exact integer residual!
"""

from __future__ import annotations

import json
import math
import time
from fractions import Fraction
from math import comb, factorial
from pathlib import Path

import mpmath as mp
import numpy as np

from exact_int_linalg import cholesky_fixed_fast, exact_llT_residual_inf
from rigorous_building_blocks import gauss_legendre_certified, iv_re_digamma_quarter


def bspline_pieces(n: int) -> list[list[Fraction]]:
    """Exact rational coefficients of M_n(-n/2 + j + s) for s in [0, 1], j = 0..n-1."""
    pieces = []
    for j in range(n):
        co = [Fraction(0)] * n
        for i in range(j + 1):
            c = Fraction((-1) ** i * comb(n, i), factorial(n - 1))
            a = j - i
            for r in range(n):
                co[r] += c * comb(n - 1, r) * Fraction(a) ** (n - 1 - r)
        pieces.append(co)
    return pieces


def frac_to_iv(fr: Fraction):
    return mp.iv.mpf(fr.numerator) / mp.iv.mpf(fr.denominator)


def eval_M8_iv(pieces_8: list[list[Fraction]], x_iv):
    """Rigorous mp.iv evaluation of centred M_8(x) (support [-4, 4]) on a narrow interval x_iv."""
    y_iv = x_iv + 4
    if y_iv.b <= 0 or y_iv.a >= 8:
        return mp.iv.mpf(0)
    # Check if x_iv lies strictly inside a single piece [j, j+1] or is an exact integer knot
    j_lo = int(mp.floor(y_iv.a))
    j_hi = int(mp.floor(y_iv.b))
    if j_lo == j_hi and 0 <= j_lo < 8:
        s_iv = y_iv - j_lo
        acc = mp.iv.mpf(0)
        for c in reversed(pieces_8[j_lo]):
            acc = acc * s_iv + frac_to_iv(c)
        return acc
    # If y_iv straddles an integer knot k (e.g. from tiny interval width around an exact integer),
    # evaluate both adjacent pieces on their respective overlaps and take interval hull!
    vals = []
    for j in range(max(0, j_lo), min(7, j_hi) + 1):
        sub_a = max(y_iv.a, mp.mpf(j))
        sub_b = min(y_iv.b, mp.mpf(j + 1))
        if sub_a <= sub_b:
            s_iv = mp.iv.mpf([sub_a, sub_b]) - j
            acc = mp.iv.mpf(0)
            for c in reversed(pieces_8[j]):
                acc = acc * s_iv + frac_to_iv(c)
            vals.append(acc)
    if y_iv.a <= 0 or y_iv.b >= 8:
        vals.append(mp.iv.mpf(0))
    lo = min(v.a for v in vals)
    hi = max(v.b for v in vals)
    return mp.iv.mpf([lo, hi])


def poly_ge_diff_piece(pieces_8: list[list[Fraction]], m: int, k: int) -> list[Fraction]:
    """Exact polynomial coefficients in s in [0, 1] of (g_e(0) - g_e((k+s)h)) / h
    = M_8(m) - (1/2) * (M_8(k - m + s) + M_8(k + m + s)).
    Note g_e(0)/h = (M_8(-m) + M_8(m))/2 = M_8(m).
    """
    # M_8(m): exact rational
    def m8_at_int(d: int) -> Fraction:
        j = d + 4
        if j <= 0 or j >= 8:
            return Fraction(0)
        return pieces_8[j][0]

    def piece_at(idx: int) -> list[Fraction]:
        j = idx + 4
        if 0 <= j < 8:
            return pieces_8[j]
        return [Fraction(0)] * 8

    g0 = m8_at_int(m)
    p1 = piece_at(k - m)
    p2 = piece_at(k + m)
    out = [Fraction(0)] * 8
    out[0] = g0
    for r in range(8):
        out[r] -= Fraction(1, 2) * (p1[r] + p2[r])
    return out


def enclose_K_integral_subinterval(
    k: int, h_iv, poly_s: list[Fraction], xs_gl, ws_gl, n_gl: int
):
    """Rigorous enclosure of int_{k h}^{(k+1) h} K(u) * h * P(u/h - k) du
    = h^2 * int_0^1 K((k + s) h) * P(s) ds,
    with K(u) = e^{-u/2} / (1 - e^{-2u}).

    For k = 0: P(0) = P'(0) = 0 exactly (verified on Fraction coeffs!), so P(s) = s^2 Q(s)
    and u * K(u) = (u e^{-u/2}) / (1 - e^{-2u}) is analytic for |u| < pi.
    For k >= 1: K(u) is analytic for Re(u) > 0, |Im(u)| < pi (and poles only at i pi Z).

    Uses Bernstein ellipse E_rho on s in [0, 1] (mapped from [-1, 1] via s = (1 + t)/2):
    - For k = 0: rho = 4.0 -> half-axes in s are A_s = (4+1/4)/4 = 17/16, B_s = (4-1/4)/4 = 15/16.
      In u = h*s (h <= 0.05): |u| <= 0.05 * (0.5 + 17/16) < 0.08 << pi!
      Bound |u e^{-u/2} / (1 - e^{-2u})| on |u| <= R_u (R_u <= 0.1) via exact power series of (1 - e^{-2u})/(2u):
        |1 - e^{-2u}| / |2u| >= 1 - sum_{j>=2} (2 R_u)^{j-1} / j! >= 1 - (e^{2 R_u} - 1 - 2 R_u)/(2 R_u) > 0.8!
    - For k >= 1: rho = 2.0 -> half-axes in s are A_s = 5/8, B_s = 3/8, so Re(s) >= 1/2 - 5/8 = -1/8,
      Re(u) = h*(k + Re(s)) >= h*(k - 1/8) >= 7h/8 > 0, |Im(u)| <= 3h/8 <= 0.02 << pi!
      On Re(u) >= u_min > 0: |1 - e^{-2u}| >= 1 - e^{-2 u_min} > 0, and |e^{-u/2}| <= e^{-u_min/2}!
    """
    # Change variable t in [-1, 1], s = (1 + t)/2, ds = dt/2.
    # Integral = (h^2 / 2) * int_{-1}^1 F(t) dt, where F(t) = K((k + s) h) * P(s).
    poly_iv = [frac_to_iv(c) for c in poly_s]

    if k == 0:
        assert poly_s[0] == 0 and poly_s[1] == 0, f"P_0 must vanish to order 2 at s=0, got {poly_s[:2]}"
        # Rewrite F(t) = (u e^{-u/2} / (1 - e^{-2u})) * (1/h) * s * Q(s), where P(s) = s^2 Q(s)
        # Wait: K(u) * P(s) = (u / (1 - e^{-2u})) * e^{-u/2} * (s / h) * Q(s)
        # Since u = h * s, s / h = u / h^2 -> wait: K(u) * P(s) = (u / (1 - e^{-2u})) * e^{-u/2} * (P(s) / (h * s))
        # = (u / (1 - e^{-2u})) * e^{-u/2} * (s * Q(s) / h)!
        # So h^2 * K(h s) * P(s) = h * [ (h s) e^{-h s / 2} / (1 - e^{-2 h s}) ] * s * Q(s).
        Q_iv = poly_iv[2:]  # Q(s) = sum_{r=0}^5 poly[r+2] s^r
        # Quadrature sum over t in [-1, 1] (note all GL nodes have s = (1+t)/2 > 0 strictly!)
        qsum = mp.iv.mpf(0)
        for xg, wg in zip(xs_gl, ws_gl):
            s = (1 + xg) / 2
            u = h_iv * s
            # Evaluate Q(s)
            qs = mp.iv.mpf(0)
            for c in reversed(Q_iv):
                qs = qs * s + c
            # K(u) * P(s) * h^2 = h^2 * (e^{-u/2} / (1 - e^{-2u})) * s^2 * qs
            # Since u > 0 strictly at GL nodes, 1 - e^{-2u} > 0 strictly!
            val = (h_iv * h_iv / 2) * (mp.iv.exp(-u / 2) / (1 - mp.iv.exp(-2 * u))) * (s * s) * qs
            qsum += wg * val

        # Trefethen ATAP Thm 19.3 error bound on E_rho with rho = 4.0:
        rho = mp.iv.mpf(4)
        # On E_rho in t: |t| <= (rho + 1/rho)/2 = 17/8 -> |s| <= (1 + 17/8)/2 = 25/16
        s_max = (1 + (rho + mp.iv.mpf(1) / rho) / 2) / 2
        u_max = h_iv * s_max
        assert u_max.b < mp.mpf("0.5"), f"u_max too large: {u_max}"
        # Lower bound on |1 - e^{-2u}| / |2u| >= 1 - (e^{2 u_max} - 1 - 2 u_max) / (2 u_max)
        denom_ratio_lb = 1 - (mp.iv.exp(2 * u_max) - 1 - 2 * u_max) / (2 * u_max)
        assert denom_ratio_lb.a > 0
        # |u e^{-u/2} / (1 - e^{-2u})| <= e^{u_max / 2} / (2 * denom_ratio_lb)
        M_kern = mp.iv.exp(u_max / 2) / (2 * denom_ratio_lb)
        # |s * Q(s)| <= s_max * sum |Q_r| s_max^r
        M_sq = mp.iv.mpf(0)
        p_pow = s_max
        for c in Q_iv:
            M_sq += abs(c) * p_pow
            p_pow *= s_max
        M_F = (h_iv / 2) * M_kern * M_sq
        err = (mp.iv.mpf(64) / 15) * M_F * (rho * rho) / ((rho * rho - 1) * (rho ** (2 * n_gl)))
        rad = err.b
        return qsum + mp.iv.mpf([-rad, rad])
    else:
        # k >= 1: Re(s) >= -1/8 on E_2 -> Re(u) >= h * (k - 1/8) > 0 strictly!
        qsum = mp.iv.mpf(0)
        for xg, wg in zip(xs_gl, ws_gl):
            s = (1 + xg) / 2
            u = h_iv * (k + s)
            ps = mp.iv.mpf(0)
            for c in reversed(poly_iv):
                ps = ps * s + c
            val = (h_iv * h_iv / 2) * (mp.iv.exp(-u / 2) / (1 - mp.iv.exp(-2 * u))) * ps
            qsum += wg * val

        rho = mp.iv.mpf(2)
        # On E_2 in t: Re(t) in [-5/4, 5/4], |Im(t)| <= 3/4 -> Re(s) in [-1/8, 9/8], |Im(s)| <= 3/8
        # |s| <= sqrt((9/8)^2 + (3/8)^2) = sqrt(90)/8 < 1.2
        s_abs_ub = mp.iv.sqrt(mp.iv.mpf(90)) / 8
        u_re_lb = h_iv * (mp.iv.mpf(k) - mp.iv.mpf(1) / 8)
        assert u_re_lb.a > 0
        # |e^{-u/2} / (1 - e^{-2u})| <= e^{-u_re_lb / 2} / (1 - e^{-2 u_re_lb})
        M_kern = mp.iv.exp(-u_re_lb / 2) / (1 - mp.iv.exp(-2 * u_re_lb))
        M_P = mp.iv.mpf(0)
        p_pow = mp.iv.mpf(1)
        for c in poly_iv:
            M_P += abs(c) * p_pow
            p_pow *= s_abs_ub
        M_F = (h_iv * h_iv / 2) * M_kern * M_P
        err = (mp.iv.mpf(64) / 15) * M_F * (rho * rho) / ((rho * rho - 1) * (rho ** (2 * n_gl)))
        rad = err.b
        return qsum + mp.iv.mpf([-rad, rad])


def enclose_spline_gram_log8(q: int, dps: int = 75, n_gl: int = 80):
    """Compute rigorous mp.iv enclosures of Toeplitz entries c[0..n-1] (Weil) and b[0..n-1] (L^2)
    on [0, log 8] with h = log(2)/q, n = 3q - 3 cubic B-spline translates.
    """
    t0 = time.time()
    mp.mp.dps = dps + 20
    mp.iv.dps = dps + 10
    n = 3 * q - 3
    h_iv = mp.iv.log(2) / q
    pieces_8 = bspline_pieces(8)

    # Certify Gauss-Legendre nodes/weights once
    xs_gl, ws_gl = gauss_legendre_certified(n_gl, dps=dps + 5)

    # Constant psi(1/4) - log pi in mp.iv
    psi_quarter = iv_re_digamma_quarter(mp.iv.mpf(0), M_shift=50, m_terms=24)
    c_arch = psi_quarter - mp.iv.log(mp.iv.pi)

    # Common pole factor: h^2 * (sinh(h/4)/(h/4))^8
    h4 = h_iv / 4
    sinh_h4 = (mp.iv.exp(h4) - mp.iv.exp(-h4)) / 2
    pole_base = 2 * (h_iv * h_iv) * ((sinh_h4 / h4) ** 8)

    # Prime powers < 8: n in {2, 3, 4, 5, 7}
    primes_lt8 = [
        (2, mp.iv.log(2) / mp.iv.sqrt(2), mp.iv.mpf(q)),      # log(2)/h = q EXACT
        (3, mp.iv.log(3) / mp.iv.sqrt(3), mp.iv.log(3) / h_iv),
        (4, mp.iv.log(2) / mp.iv.mpf(2), mp.iv.mpf(2 * q)),   # log(4)/h = 2q EXACT
        (5, mp.iv.log(5) / mp.iv.sqrt(5), mp.iv.log(5) / h_iv),
        (7, mp.iv.log(7) / mp.iv.sqrt(7), mp.iv.log(7) / h_iv),
    ]

    c_iv = []
    b_iv = []
    for m in range(n):
        # B entry: h * M_8(m)
        m8_m = eval_M8_iv(pieces_8, mp.iv.mpf(m))
        b_iv.append(h_iv * m8_m)

        # Pole term: pole_base * cosh(m h / 2)
        mh2 = (m * h_iv) / 2
        cosh_mh2 = (mp.iv.exp(mh2) + mp.iv.exp(-mh2)) / 2
        pole_m = pole_base * cosh_mh2

        # Prime term: sum (Lambda(p^e)/sqrt(p^e)) * h * (M_8(log(n)/h - m) + M_8(-log(n)/h - m))
        pr_m = mp.iv.mpf(0)
        for _, wt_iv, u_over_h in primes_lt8:
            t_pos = eval_M8_iv(pieces_8, u_over_h - m)
            t_neg = eval_M8_iv(pieces_8, -u_over_h - m)
            pr_m += wt_iv * h_iv * (t_pos + t_neg)

        # Archimedean term: g_e(0) * c_arch + 2 * (I + g_e(0) * K_tail(U_max))
        ge0 = h_iv * m8_m
        K_int = mp.iv.mpf(0)
        # Support of g_e(u) is [0, (m + 4) h]
        n_sub = m + 4
        for k in range(n_sub):
            poly_s = poly_ge_diff_piece(pieces_8, m, k)
            # Check if polynomial is identically zero
            if any(c != 0 for c in poly_s):
                K_int += enclose_K_integral_subinterval(k, h_iv, poly_s, xs_gl, ws_gl, n_gl)

        U_max = n_sub * h_iv
        y = mp.iv.exp(-U_max / 2)
        # K_tail(U) = atanh(y) + atan(y) = 2 * sum_{k=0}^inf y^{4k+1}/(4k+1) (strictly positive!)
        # For fast convergence even at small U, use mp.iv.log((1+y)/(1-y))/2 + mp.iv.atan2(y, 1)
        ktail = mp.iv.log((1 + y) / (1 - y)) / 2 + mp.iv.atan2(y, mp.iv.mpf(1))
        arch_m = ge0 * c_arch + 2 * (K_int + ge0 * ktail)
        c_iv.append(pole_m + arch_m - pr_m)

    max_c_w = max(float(v.b - v.a) for v in c_iv)
    max_b_w = max(float(v.b - v.a) for v in b_iv)
    return {
        "q": q,
        "n": n,
        "h_iv": h_iv,
        "c_iv": c_iv,
        "b_iv": b_iv,
        "max_c_width": max_c_w,
        "max_b_width": max_b_w,
        "assembly_sec": round(time.time() - t0, 2),
    }


def certify_simplicity_exact(q: int, dps: int = 75, n_gl: int = 80, B_bits: int = 220):
    """Certify lambda_1(G, B) <= U_1 < s_2 < lambda_2(G, B) for the EXACT spline pencil (G, B) on [0, log 8]."""
    t0 = time.time()
    enc = enclose_spline_gram_log8(q, dps=dps, n_gl=n_gl)
    n = enc["n"]
    c_iv = enc["c_iv"]
    b_iv = enc["b_iv"]

    # Step 1: Compute approximate ground eigenvector v and lambda_2 in floating-point mpmath (untrusted witness!)
    mp.mp.dps = dps + 20
    G_mp = mp.matrix(n, n)
    B_mp = mp.matrix(n, n)
    for i in range(n):
        for j in range(n):
            G_mp[i, j] = (mp.mpf(c_iv[abs(i - j)].a) + mp.mpf(c_iv[abs(i - j)].b)) / 2
            B_mp[i, j] = (mp.mpf(b_iv[abs(i - j)].a) + mp.mpf(b_iv[abs(i - j)].b)) / 2
    Lc = mp.cholesky(B_mp)
    Li = mp.inverse(Lc)
    Cn = Li * G_mp * Li.T
    E, Qm = mp.eigsy(Cn)
    order = sorted(range(n), key=lambda i: E[i])
    i0, i1 = order[0], order[1]
    ev1, ev2 = E[i0], E[i1]
    v_mp = Li.T * Qm[:, i0]
    # Normalize v_mp so max|v_j| = 1, and convert to exact point intervals (exact witness vector!)
    vmax = max(abs(v_mp[j]) for j in range(n))
    v_exact = [mp.iv.mpf(v_mp[j] / vmax) for j in range(n)]

    # Step 2: RIGOROUS UPPER BOUND on lambda_1(G, B) via Rayleigh quotient of v_exact in mp.iv!
    num_iv = mp.iv.mpf(0)
    den_iv = mp.iv.mpf(0)
    for i in range(n):
        vi = v_exact[i]
        for j in range(n):
            d = abs(i - j)
            vj = v_exact[j]
            num_iv += vi * c_iv[d] * vj
            den_iv += vi * b_iv[d] * vj
    assert den_iv.a > 0, "Rayleigh denominator not strictly positive"
    rq_iv = num_iv / den_iv
    U1 = rq_iv.b  # PROVED: lambda_1(G_exact, B_exact) <= U1

    # Step 3: RIGOROUS LOWER BOUND on lambda_2(G, B) via Courant-Fischer on an EXPLICIT rank-(n-1) matrix Z!
    # Pick target s2 = 0.999999 * ev2 as an exact decimal/rational point.
    s2_mp = ev2 * (1 - mp.mpf("1e-6"))
    s2_iv = mp.iv.mpf(s2_mp)

    # Construct an explicit exact witness matrix Z (n x (n-1)) with an (n-1)x(n-1) identity submatrix
    # (so rank(Z) == n - 1 is an EXACT ALGEBRAIC IDENTITY!).
    bvec = B_mp * v_mp
    kk = max(range(n), key=lambda j: abs(bvec[j]))
    z_ratios = []  # z_ratios[col] = exact -bvec[j]/bvec[kk] for the row j != kk
    col_rows = [j for j in range(n) if j != kk]
    for j in col_rows:
        z_ratios.append(mp.iv.mpf(-bvec[j] / bvec[kk]))

    # Enclose EVERY entry of M = Z^T (G - s2 B) Z strictly in mp.iv!
    # Note: (Z^T A Z)[a, b] = A[r_a, r_b] + z_a * A[kk, r_b] + z_b * A[r_a, kk] + z_a * z_b * A[kk, kk]
    # where A = G - s2 B is Toeplitz with entry a_iv[d] = c_iv[d] - s2_iv * b_iv[d]!
    a_iv = [c_iv[d] - s2_iv * b_iv[d] for d in range(n)]
    m_dim = n - 1
    scale_B = mp.ldexp(1, B_bits)
    M_int = np.empty((m_dim, m_dim), dtype=object)
    M_rad = np.zeros((m_dim, m_dim), dtype=object)
    max_entry_rad = mp.mpf(0)

    for a in range(m_dim):
        ra = col_rows[a]
        za = z_ratios[a]
        for b in range(a, m_dim):
            rb = col_rows[b]
            zb = z_ratios[b]
            entry_iv = (
                a_iv[abs(ra - rb)]
                + za * a_iv[abs(kk - rb)]
                + zb * a_iv[abs(ra - kk)]
                + za * zb * a_iv[0]
            )
            sc = entry_iv * scale_B
            lo_i = int(mp.floor(sc.a))
            hi_i = int(mp.ceil(sc.b))
            mid_i = (lo_i + hi_i) >> 1
            rad_i = max(mid_i - lo_i, hi_i - mid_i)
            M_int[a, b] = mid_i
            M_int[b, a] = mid_i
            M_rad[a, b] = rad_i
            M_rad[b, a] = rad_i
            r_mp = (mp.iv.mpf(rad_i) / scale_B).b
            if r_mp > max_entry_rad:
                max_entry_rad = r_mp

    # Exact operator-norm enclosure bound ||M_exact - M_int * 2^{-B}||_2 <= ||M_rad||_inf * 2^{-B}
    max_row_rad_int = max(sum(int(M_rad[a, b]) for b in range(m_dim)) for a in range(m_dim))
    c_err_M = (mp.iv.mpf(max_row_rad_int) / scale_B).b

    # Certify M_int * 2^{-B} - c_err_M * I > 0 via exact integer Cholesky + exact integer residual!
    shift_int = max_row_rad_int + 1  # strictly > c_err_M * 2^B
    M_limbs = max(12, (B_bits + 40 + 23) // 24)
    Lm, fail = cholesky_fixed_fast(M_int, B_bits, shift_int, M_limbs=M_limbs)
    assert Lm is not None, f"Complement Cholesky failed at pivot {fail}!"
    r_int = exact_llT_residual_inf(M_int, B_bits, shift_int, Lm)
    r_ub = (mp.iv.mpf(r_int) / (scale_B * scale_B)).b
    # Need (shift_int * 2^{-B} - c_err_M) > r_ub? Wait:
    # Actually we want M_exact = M_tilde + E_enc >= (shift_int * 2^{-B} - c_err_M - r_ub) I + L L^T!
    # Since L is lower-triangular with positive diagonal, even if shift_int is tiny,
    # let's pick a positive shift s_pos = 1e-18 (or 0.5 * lambda_min(M)) so we have HUGE margin over r_ub!
    # Check min eigenvalue of M_int * 2^{-B} first: if shift_int * 2^{-B} - c_err_M <= r_ub, bump shift!
    margin = (mp.iv.mpf(shift_int) / scale_B - mp.iv.mpf(c_err_M) - mp.iv.mpf(r_ub)).a
    if margin <= 0:
        # Use shift = 1e-18 (still << lambda_min(M) ~ 1e-13? Let's compute smallest diag or half of ev2 - s2!)
        shift_pos = int(mp.ceil((mp.iv.mpf(c_err_M) + mp.iv.mpf(r_ub) * 1000).b * scale_B))
        Lm, fail = cholesky_fixed_fast(M_int, B_bits, shift_pos, M_limbs=M_limbs)
        assert Lm is not None, f"Positive-margin complement Cholesky failed at pivot {fail}!"
        r_int = exact_llT_residual_inf(M_int, B_bits, shift_pos, Lm)
        r_ub = (mp.iv.mpf(r_int) / (scale_B * scale_B)).b
        margin = (mp.iv.mpf(shift_pos) / scale_B - mp.iv.mpf(c_err_M) - mp.iv.mpf(r_ub)).a
    assert margin > 0, f"Complement margin not positive: {margin}"
    assert U1 < s2_iv.a, f"No gap: U1={U1} >= s2={s2_iv.a}"

    return {
        "q": q,
        "window": "log 8",
        "n": n,
        "dps": dps,
        "n_gl": n_gl,
        "bits": B_bits,
        "max_G_entry_enclosure_width": f"{enc['max_c_width']:.3e}",
        "max_B_entry_enclosure_width": f"{enc['max_b_width']:.3e}",
        "lambda_1_rigorous_upper_bound": mp.nstr(mp.mpf(U1), 10),
        "lambda_2_rigorous_lower_bound_s2": mp.nstr(mp.mpf(s2_iv.a), 10),
        "certified_ratio_lb_s2_over_U1": mp.nstr(mp.mpf(s2_iv.a) / mp.mpf(U1), 6),
        "complement_M_enclosure_op_norm_bound": mp.nstr(mp.mpf(c_err_M), 4),
        "complement_exact_cholesky_residual_r": mp.nstr(mp.mpf(r_ub), 4),
        "complement_certified_positivity_margin": mp.nstr(mp.mpf(margin), 4),
        "EXACT_PENCIL_SIMPLE_CERTIFIED": True,
        "seconds": round(time.time() - t0, 2),
    }


if __name__ == "__main__":
    out_path = Path("data/certified_spline_simplicity.json")
    out_path.parent.mkdir(parents=True, exist_ok=True)
    res = {}
    for q in (15, 20):
        print(f"Certifying EXACT spline pencil simplicity on [0, log 8] for q={q} (n={3*q-3})...", flush=True)
        r = certify_simplicity_exact(q, dps=70, n_gl=72, B_bits=220)
        res[f"q={q}_log8_n={3*q-3}"] = r
        print(json.dumps(r, indent=2), flush=True)
    out_path.write_text(json.dumps(res, indent=2), encoding="utf-8")
