"""Log 72 probe: candidate constructions for the Weil pairing, tested against the bridge criteria.

Part 1 (termwise positivity). On a window [-a, a] the pole-free Weil form splits exactly as
    Q_a^o(f) = E_a(f) - c_a ||f||^2,
    E_a(f)   = int_0^{2a} J(h) ||f - tau_h f||^2 dh + sum_{log n < 2a} Lambda(n) n^{-1/2} ||f - tau_{log n} f||^2,
    c_a      = 2 P_a - V_a,   P_a = sum_{log n < 2a} Lambda(n) n^{-1/2},
    V_a      = beta_r + int_0^{2a} (1/h - 2 J(h)) dh,   beta_r = -gamma_E - log(2 pi r), r = 2a,
with J(h) = e^{-h/2}/(1 - e^{-2h}) and zero extension outside the window.  E_a is a Dirichlet form
(positive), so any construction that carries the cross terms through positive pieces overshoots the
Weil diagonal by c_a.  The identity is checked against the Log 68 assembly on a polynomial test.

Part 2 (sign of disjoint effective cross terms).  For a narrow positive bump f and its translate,
    Q(f, tau_d f) = int C_f(s) [2 cosh((d+s)/2) - J(d+s)] ds - sum_n Lambda(n) n^{-1/2} C_f(log n - d),
valid for d larger than the support width.  It changes sign with d, which rules out log-concave
(or log-convex) determinant Hessians with positivity-preserving maps.

Part 3 (function-field calibration).  For curves over F_q, the Weil form on degree tests is
    Q_{mn} = q^{-|k|/2} s_{|k|},  k = m - n,  s_0 = 2g,  s_k = sum_j alpha_j^k,
the ruling part is Pi_{mn} = q^{k/2} + q^{-k/2}, and Q^o = Q - Pi has off-diagonal -q^{-k/2} N_k.
The probe counts points, builds these matrices, and checks the same structure that Parts 1-2 test
over Q: Markov sign, one negative pole-free eigenvalue (Hodge index, a theorem here), termwise
overshoot, oscillating cross terms, and the exact compactly supported null vector.

Run: python scripts/one_construction_probe.py  (writes data/one_construction_probe.json)
"""
import json
import math
import os
import sys

import mpmath as mp
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import connes_window_bottom_probe as cw  # noqa: E402  (Log 68 assembly)


# --------------------------------------------------------------------------- arithmetic helpers

def mangoldt_table(N):
    lam = [0.0] * (N + 1)
    sieve = list(range(N + 1))
    for p in range(2, N + 1):
        if sieve[p] == p:                      # p prime
            for m in range(p, N + 1, p):
                if sieve[m] == m:
                    sieve[m] = p
            pk = p
            while pk <= N:
                lam[pk] = math.log(p)
                pk *= p
    return lam


def J(h):
    return mp.exp(-h / 2) / (-mp.expm1(-2 * h))


# --------------------------------------------------------------------------- Part 1

def part1(windows):
    mp.mp.dps = 30
    Nmax = int(math.exp(2 * max(windows))) + 2
    lam = mangoldt_table(Nmax)
    rows = []
    for a in windows:
        a_mp = mp.mpf(a)
        X = mp.e ** (2 * a_mp)
        P = mp.fsum(mp.mpf(lam[n]) / mp.sqrt(n) for n in range(2, Nmax + 1) if n < X and lam[n])
        beta = -mp.euler - mp.log(2 * mp.pi * 2 * a_mp)
        Vint = mp.quad(lambda h: 1 / h - 2 * J(h), [0, 2 * a_mp])
        V = beta + Vint
        c = 2 * P - V
        rows.append({"a": a, "P_a": float(P), "two_e_a": float(2 * mp.e ** a_mp), "V_a": float(V),
                     "c_a": float(c), "c_a_over_e_a": float(c / mp.e ** a_mp)})
    return rows


def identity_check(a=0.85, D=8):
    """Q_a^o(f) from the Log 68 assembly versus E_a(f) - c_a ||f||^2 by direct quadrature."""
    mp.mp.dps = 40
    a = mp.mpf(a)
    f = lambda x: 1 + mp.mpf('0.7') * x / a - mp.mpf('1.3') * (x / a) ** 2 + mp.mpf('0.4') * (x / a) ** 3
    # coefficients in the orthonormal Legendre basis (exact: f has degree 3 < D)
    xs, ws = cw.gauss_legendre(D + 10)
    X = [a * x for x in xs]
    W = [a * w for w in ws]
    coef = [mp.fsum(W[m] * f(X[m]) * cw.basis_vals(a, D, X[m])[i] for m in range(len(X))) for i in range(D)]
    B = cw.blocks(a, D, pole=False)
    Qo = mp.mpf(0)
    for par in (0, 1):
        idx, M = B[par]
        v = mp.matrix([coef[i] for i in idx])
        Qo += (v.T * M * v)[0]
    gx, gw = cw.gauss_legendre(12)               # exact for the degree-6 integrands below

    def C(h):
        if h >= 2 * a:
            return mp.mpf(0)
        lo, hi = -a, a - h
        return mp.fsum((hi - lo) / 2 * w_ * f(lo + (hi - lo) * (x_ + 1) / 2) * f(lo + (hi - lo) * (x_ + 1) / 2 + h)
                       for x_, w_ in zip(gx, gw))

    norm2 = C(mp.mpf(0))
    jump = mp.quad(lambda h: J(h) * (2 * norm2 - 2 * C(h)), [0, a, 2 * a])
    lam = mangoldt_table(int(mp.e ** (2 * a)) + 2)
    primes = mp.fsum(mp.mpf(lam[n]) / mp.sqrt(n) * (2 * norm2 - 2 * C(mp.log(n)))
                     for n in range(2, len(lam)) if lam[n] and mp.log(n) < 2 * a)
    E = jump + primes
    c = [r for r in part1([float(a)])][0]["c_a"]
    mp.mp.dps = 40
    return {"a": float(a), "D": D, "Qo_assembly": float(Qo), "E_minus_c_norm2": float(E - mp.mpf(c) * norm2),
            "E_a": float(E), "c_a": c, "norm2": float(norm2), "abs_diff": float(abs(Qo - (E - mp.mpf(c) * norm2)))}


# --------------------------------------------------------------------------- Part 2

def part2(w=0.03, dmax=3.0):
    """Float64 is enough here: only signs and a few digits are reported."""
    mp.mp.dps = 25
    hstar = mp.findroot(lambda h: J(h) - 2 * mp.cosh(h / 2), 0.27)
    gx, gw = np.polynomial.legendre.leggauss(40)            # exact for the degree-12 autocorrelation

    def bump(x):
        return np.where(np.abs(x) < w, (1 - (x / w) ** 2) ** 3, 0.0)

    xs = w * gx
    norm = math.sqrt(np.sum(w * gw * bump(xs) ** 2))

    def Cf(s):
        s = abs(s)
        if s >= 2 * w:
            return 0.0
        lo, hi = -w, w - s
        x = lo + (hi - lo) * (gx + 1) / 2
        return float(np.sum((hi - lo) / 2 * gw * bump(x) * bump(x + s))) / norm ** 2

    int_f = float(np.sum(w * gw * bump(xs))) / norm
    sx, sw = np.polynomial.legendre.leggauss(80)
    Cs = np.array([Cf(2 * w * t) for t in sx])
    lam = mangoldt_table(int(math.exp(dmax + 1)) + 2)
    Jf = lambda h: np.exp(-h / 2) / (-np.expm1(-2 * h))

    def cross(d):
        s = 2 * w * sx
        cont = float(np.sum(2 * w * sw * Cs * (2 * np.cosh((d + s) / 2) - Jf(d + s))))
        pr = sum(lam[n] / math.sqrt(n) * Cf(math.log(n) - d)
                 for n in range(2, len(lam)) if lam[n] and abs(math.log(n) - d) < 2 * w)
        return cont - pr

    grid = [0.07, 0.1, 0.15, 0.2, 0.25, 0.3, 0.4, 0.5, 0.6, math.log(2), 0.8, 0.9, 1.0, math.log(3),
            1.2, 1.3, math.log(4), 1.5, math.log(5), 1.7, 1.8, math.log(7), 2.1, math.log(8), math.log(9),
            2.25, math.log(11), 2.5, math.log(13), 2.7, 2.8, math.log(17)]
    vals = [(round(d, 6), float(cross(d))) for d in grid if d <= dmax]
    # sign changes on a fine grid
    fine = [0.07 + 0.005 * i for i in range(int((dmax - 0.07) / 0.005) + 1)]
    sv = [cross(d) for d in fine]
    changes = [round(fine[i], 3) for i in range(len(fine) - 1) if sv[i] * sv[i + 1] < 0]
    return {"bump_halfwidth": float(w), "int_f": int_f, "h_star": float(hstar),
            "cross_terms": vals, "sign_changes_grid_0.005": changes}


# --------------------------------------------------------------------------- Part 3

def count_points(coeffs, p, ext):
    """Points on y^2 = sum coeffs[i] x^i (odd degree, one point at infinity) over F_{p^ext}, ext in {1,2}."""
    if ext == 1:
        elems = [(x, 0) for x in range(p)]
    else:
        elems = [(x, y) for x in range(p) for y in range(p)]
    # F_{p^2} = F_p[i]/(i^2 - nr), nr a non-residue
    nr = next(r for r in range(2, p) if pow(r, (p - 1) // 2, p) == p - 1)

    def mul(u, v):
        return ((u[0] * v[0] + nr * u[1] * v[1]) % p, (u[0] * v[1] + u[1] * v[0]) % p)

    def add(u, v):
        return ((u[0] + v[0]) % p, (u[1] + v[1]) % p)

    def power(u, e):
        r = (1, 0)
        while e:
            if e & 1:
                r = mul(r, u)
            u = mul(u, u)
            e >>= 1
        return r

    qq = p ** ext
    total = 1                                       # point at infinity
    for x in elems:
        v = (0, 0)
        xp = (1, 0)
        for c in coeffs:
            v = add(v, mul((c % p, 0), xp))
            xp = mul(xp, x)
        if v == (0, 0):
            total += 1
        elif power(v, (qq - 1) // 2) == (1, 0):
            total += 2
    return total


def curve_data(name, coeffs, p, g, K):
    N1 = count_points(coeffs, p, 1)
    s1 = p + 1 - N1
    if g == 1:
        poly = [1, -s1, p]                          # T^2 - s1 T + p, roots alpha_j
    else:
        N2 = count_points(coeffs, p, 2)
        s2 = p * p + 1 - N2
        e1, e2 = s1, (s1 * s1 - s2) // 2
        poly = [1, -e1, e2, -p * e1, p * p]
    alphas = np.roots(poly)
    q = float(p)
    s = {k: float(np.real(np.sum(alphas ** k))) for k in range(1, 2 * K + 1)}
    Nk = {k: q ** k + 1 - s[k] for k in s}
    size = 2 * K + 1
    Q = np.zeros((size, size))
    Pi = np.zeros((size, size))
    for m in range(size):
        for n in range(size):
            k = abs(m - n)
            Q[m, n] = 2 * g if k == 0 else q ** (-k / 2) * s[k]
            Pi[m, n] = q ** ((m - n) / 2) + q ** ((n - m) / 2)
    Qo = Q - Pi
    eQ = np.linalg.eigvalsh(Q)
    eQo, VQo = np.linalg.eigh(Qo)
    ground = VQo[:, 0] * np.sign(VQo[:, 0].sum())
    # termwise overshoot and the identity Qo = E - V_term I on a random test
    Vterm = 2 * sum(q ** (-k / 2) * Nk[k] for k in range(1, 2 * K + 1)) + 2 - 2 * g
    rng = np.random.default_rng(1)
    f = rng.standard_normal(size)
    E = 0.0
    for k in range(1, 2 * K + 1):
        fz = np.concatenate([f, np.zeros(k)])
        sh = np.concatenate([np.zeros(k), f])
        E += q ** (-k / 2) * Nk[k] * np.sum((fz - sh) ** 2)
    ident = float(abs(f @ Qo @ f - (E - Vterm * f @ f)))
    # exact null vector: F(z) = prod_j (z - e^{i theta_j}), coefficients real
    thetas = np.angle(alphas)
    null = np.real(np.poly(np.exp(1j * thetas)))[::-1]
    fnull = np.zeros(size)
    fnull[:len(null)] = null
    tol = 1e-12 * float(np.max(np.abs(eQo)))     # relative to the matrix scale (entries reach q^K)
    hodge_neg = int(np.sum(eQo < -tol))
    cross_signs = "".join("+" if q ** (-k / 2) * s[k] > 0 else "-" for k in range(1, 2 * K + 1))
    return {"curve": name, "p": p, "genus": g, "K": K, "N_k": {k: int(round(Nk[k])) for k in range(1, 7)},
            "abs_alpha_over_sqrt_q": [float(abs(x) / math.sqrt(q)) for x in alphas],
            "min_eig_Q": float(eQ.min()), "rank_Q": int(np.sum(eQ > 1e-9 * max(1.0, float(eQ.max())))),
            "negative_eigs_Qo": hodge_neg, "lowest_eigs_Qo": [float(x) for x in eQo[:3]],
            "ground_state_min_entry": float(ground.min()),
            "offdiag_Qo_max": float(max(Qo[m, n] for m in range(size) for n in range(size) if m != n)),
            "V_termwise": float(Vterm), "V_termwise_over_q_K": float(Vterm / q ** K),
            "identity_residual": ident, "null_vector_Q_value": float(fnull @ Q @ fnull),
            "null_vector_support": len(null), "cross_term_signs_k1_to_2K": cross_signs}


def part3():
    out = []
    for K in (4, 8, 12):
        out.append(curve_data("y^2 = x^3 + x + 1", [1, 1, 0, 1], 5, 1, K))
        out.append(curve_data("y^2 = x^5 + x^2 + 1", [1, 0, 1, 0, 0, 1], 5, 2, K))
    return out


def profile_prime_energy(windows):
    """Prime-shift energy 2 sum w_n C_f(log n) of the fixed positive profile f = a^{-1/2} phi(x/a),
    phi(s) = 1 - s^2 normalized; it bounds -lambda_1^o(a) from below up to O(log a) archimedean terms."""
    lam = mangoldt_table(int(math.exp(2 * max(windows))) + 2)
    gx, gw = np.polynomial.legendre.leggauss(40)
    phi = lambda s: np.where(np.abs(s) < 1, 1 - s * s, 0.0)
    nrm = math.sqrt(np.sum(gw * phi(gx) ** 2))

    def Cphi(s):
        s = abs(s)
        if s >= 2:
            return 0.0
        lo, hi = -1, 1 - s
        x = lo + (hi - lo) * (gx + 1) / 2
        return float(np.sum((hi - lo) / 2 * gw * phi(x) * phi(x + s))) / nrm ** 2

    rows = []
    for a in windows:
        A = 2 * sum(lam[n] / math.sqrt(n) * Cphi(math.log(n) / a)
                    for n in range(2, len(lam)) if lam[n] and math.log(n) < 2 * a)
        rows.append({"a": a, "prime_energy": A, "e_a_over_a": math.exp(a) / a, "ratio": A / (math.exp(a) / a)})
    return rows


if __name__ == "__main__":
    res = {}
    res["part1_windows"] = part1([0.3465, 0.5, 0.6931, 0.85, 1.0, 1.2824, 1.5, 2.0, 2.5, 3.0, 4.0, 5.0])
    res["part1_identity_check"] = identity_check()
    res["part1_profile_prime_energy"] = profile_prime_energy([1.2824, 2.0, 3.0, 4.0, 5.0])
    res["part2_disjoint_bumps"] = part2()
    res["part3_function_field"] = part3()
    out = os.path.join(HERE, "..", "data", "one_construction_probe.json")
    with open(out, "w") as fh:
        json.dump(res, fh, indent=1)
    print(json.dumps(res, indent=1))
