"""Rational upper bound for pi times the single-seed prime-pair coefficient."""

from fractions import Fraction as F
from math import factorial


STOP = 32
CELLS_PER_UNIT = 16
FACTORS = 8
SCALE = 10**9
TAYLOR_ORDER = 30


def round_up(x, scale=SCALE):
    return F(-((-x.numerator * scale) // x.denominator), scale)


def round_down(x):
    return -round_up(-x)


def sinc_abs_bounds(lo, hi):
    """Bound |sinc| using its midpoint Taylor polynomial and |sinc'| <= 1/2."""
    z = (lo + hi) / 2
    term = approx = F(1)
    for k in range(1, TAYLOR_ORDER + 1):
        term *= -z**2 / ((2 * k) * (2 * k + 1))
        approx += term
    degree = 2 * TAYLOR_ORDER + 2
    remainder = z**degree / factorial(degree + 1)
    error = remainder + (hi - lo) / 4
    return max(F(0), round_down(abs(approx) - error)), min(
        F(1), round_up(abs(approx) + error)
    )


def symbol_upper(t):
    # b(t) = lim_{M->infinity} log M - sum_{n<M} g(n) - log(2*pi)
    # with g(n)=(n+1/2)/((n+1/2)^2+t^2). For t<=32, g is decreasing
    # on [64,infinity), so the tail sum dominates its integral. Also
    # sqrt((64.5)^2+32^2)/(2*pi) < 12 < exp(5/2).
    total = F(5, 2)
    for n in range(64):
        v = F(2 * n + 1, 2)
        total -= v / (v * v + t * t)
    return round_up(total)


def cell_upper(left, right):
    p_lo = p_hi = F(1)
    for j in range(1, FACTORS + 1):
        a, b = sinc_abs_bounds(left / 2**j, right / 2**j)
        p_lo *= a
        p_hi *= b
    # The unused factors are positive. sinc(v) >= 1-v^2/6 gives the
    # product lower bound 1 - sum_{j>FACTORS} (right/2^j)^2 / 6.
    p_lo *= 1 - right**2 / (18 * 4**FACTORS)
    b_upper = symbol_upper(right)  # Every summand in this upper bound increases.
    if b_upper < 0:
        weight = (left * left + F(1, 4))**4 * p_lo**4
    else:
        weight = (right * right + F(1, 4))**4 * p_hi**4
    return round_up((right - left) * b_upper * weight, scale=10**4)


def main():
    total = sum(
        cell_upper(F(n, CELLS_PER_UNIT), F(n + 1, CELLS_PER_UNIT))
        for n in range(STOP * CELLS_PER_UNIT)
    )
    # At t>=32 the same decreasing-tail bound, started at ceil(t), gives
    # b(t) <= log(t). The first five sinc factors give |P(t)| <= 2^15/t^5.
    # Integrate t^-12 log(t) exactly and use log(32)<4.
    tail = (1 + F(1, 4 * STOP**2))**4 * F(2**60, STOP**11) * (
        F(4, 11) + F(1, 121)
    )
    tail = round_up(tail, scale=10**4)
    print(f"Compact interval upper bound: {total}")
    print(f"Infinite tail upper bound: {tail}")
    print(f"Upper bound for pi times the variance coefficient: {total + tail}")
    assert total + tail < 0


if __name__ == "__main__":
    main()
