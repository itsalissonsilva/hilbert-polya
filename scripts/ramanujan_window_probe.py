"""Ramanujan form of the window index: full spectra, the near-threshold cluster, and random primes.

With the compressed prime-shift operator A_a = sum_{log n < 2a} w_n (tau_{log n} + tau_{log n}^*),
w_n = Lambda(n) n^{-1/2}, and the archimedean Dirichlet form D_arch of Log 72 (A),
    Q_a^o = D_arch + V_a - A_a,   so   A_a - D_arch = V_a - Q_a^o.
The window Hodge index (one negative eigenvalue of Q_a^o) says A_a - D_arch has exactly one
eigenvalue above V_a.  This probe computes, from the Log 68 assembly:

  spectra   all eigenvalues of Q_a (with pole) and Q_a^o (pole-free), both parities;
            counts below thresholds eps, and the interlacing lambda_1(Q) <= lambda_2(Q^o) <= lambda_3(Q)
            forced by the rank-two pole term.
  cramer    the same window form with the primes replaced by a Cramer random set
            (n included with probability 1/log n, prime powers of included n kept),
            counting negative eigenvalues of Q^o and of Q.

Usage:
  python scripts/ramanujan_window_probe.py SPECTRUM a D dps      -> spectrum_T{a}_D{D}.json
  python scripts/ramanujan_window_probe.py CRAMER a D dps draws seed -> cramer_T{a}_D{D}_s{seed}.json
  python scripts/ramanujan_window_probe.py COLLECT DIR           -> merged JSON to stdout
"""
import glob
import json
import math
import os
import random
import sys
import time

import mpmath as mp

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import connes_window_bottom_probe as cw  # noqa: E402


def weights_custom(T, kmax, lam_of):
    """Same as cw.weights, with Lambda(n) supplied by lam_of(n) (an mpf, possibly 0)."""
    T = mp.mpf(T)
    r = 2 * T
    xs, ws = cw.gauss_legendre(kmax + 80)
    w = [mp.mpf(0)] * (kmax + 1)
    H = mp.mpf(0)
    for k in range(kmax + 1):
        if k:
            H += mp.mpf(1) / k
        w[k] = 2 * H
    for x, wt in zip(xs, ws):
        h = T * (1 - x)
        Jr = mp.exp(-h / 2) / (-mp.expm1(-2 * h)) - 1 / (2 * h)
        P = cw.legendre_vals(kmax, x)
        f = -2 * T * wt * Jr
        for k in range(kmax + 1):
            w[k] += f * P[k]
    n = 2
    while mp.log(n) < 2 * T:
        lam = lam_of(n)
        if lam:
            P = cw.legendre_vals(kmax, 1 - mp.log(n) / T)
            f = -2 * lam / mp.sqrt(n)
            for k in range(kmax + 1):
                w[k] += f * P[k]
        n += 1
    beta = -mp.euler - mp.log(2 * mp.pi * r)
    return w, beta


def weights_points(T, kmax, points):
    """Weight vector with the prime part replaced by an explicit list of (shift h, weight c):
    each contributes -2 c P_k(1 - h/T), i.e. the term -2 c C(h) in the form."""
    w, beta = weights_custom(T, kmax, lambda n: mp.mpf(0))
    for h, c in points:
        P = cw.legendre_vals(kmax, 1 - h / mp.mpf(T))
        for k in range(kmax + 1):
            w[k] += -2 * c * P[k]
    return w, beta


def blocks_custom(T, D, tab, lam_of, pole, points=None):
    if points is None:
        w, beta = weights_custom(T, 2 * D + 1, lam_of)
    else:
        w, beta = weights_points(T, 2 * D + 1, points)
    a = cw.pole_vec(T, D)
    out = {}
    for par in (0, 1):
        idx = list(range(par, D, 2))
        M = mp.matrix(len(idx), len(idx))
        for p, i in enumerate(idx):
            for q, j in enumerate(idx):
                if q < p:
                    M[p, q] = M[q, p]
                    continue
                c = tab[(i, j)]
                s = mp.sqrt((2 * i + 1) * (2 * j + 1)) / 2 * (-1) ** i
                v = s * mp.fsum(c[k] * w[k] for k in range(len(c)))
                if i == j:
                    v += beta
                if pole:
                    v += 2 * (-1) ** i * a[i] * a[j]
                M[p, q] = v
        out[par] = (idx, M)
    return out


def eigs(B):
    vals = []
    for par in (0, 1):
        _, M = B[par]
        E = mp.eigsy(M, eigvals_only=True)
        vals += [(E[k], par) for k in range(len(E))]
    vals.sort(key=lambda t: t[0])
    return vals


def spectrum(T, D, dps):
    mp.mp.dps = dps
    t0 = time.time()
    tab = cw.conv_table(D)
    Bp = cw.blocks(mp.mpf(T), D, tab, pole=True)
    Bn = cw.blocks(mp.mpf(T), D, tab, pole=False)
    eq, eo = eigs(Bp), eigs(Bn)
    thresholds = [1e-3, 1e-6, 1e-10, 1e-15, 1e-20, 1e-30, 1e-40, 1e-50]
    cnt_Q = {str(e): sum(1 for v, _ in eq if v < e) for e in thresholds}
    cnt_Qo = {str(e): sum(1 for v, _ in eo if 0 <= v < e) for e in thresholds}
    out = {"T": T, "D": D, "dps": dps,
           "Q_lowest": [(mp.nstr(v, 5), p) for v, p in eq[:12]],
           "Qo_lowest": [(mp.nstr(v, 5), p) for v, p in eo[:12]],
           "Qo_negative_count": sum(1 for v, _ in eo if v < 0),
           "Q_negative_count": sum(1 for v, _ in eq if v < 0),
           "count_Q_below": cnt_Q, "count_Qo_in_0_eps": cnt_Qo,
           "interlacing_l1Q_le_l2Qo_le_l3Q": bool(eq[0][0] <= eo[1][0] <= eq[2][0]),
           "Q_top": mp.nstr(eq[-1][0], 5), "time_s": round(time.time() - t0, 1)}
    return out


def cramer_lam(seed, N):
    rng = random.Random(seed)
    primes = [2] + [n for n in range(3, N + 1) if rng.random() < 1 / math.log(n)]
    lam = {}
    for p in primes:
        pk = p
        while pk <= N:
            lam[pk] = math.log(p)
            pk *= p
    return lam, primes


def cramer(T, D, dps, draws, seed):
    mp.mp.dps = dps
    t0 = time.time()
    tab = cw.conv_table(D)
    N = int(math.exp(2 * T)) + 1
    rows = []
    for d in range(draws):
        lam, primes = cramer_lam(seed * 1000 + d, N)
        lam_of = lambda n, lam=lam: mp.mpf(lam[n]) if n in lam else mp.mpf(0)
        eo = eigs(blocks_custom(T, D, tab, lam_of, pole=False))
        eq = eigs(blocks_custom(T, D, tab, lam_of, pole=True))
        rows.append({"primes": primes, "Qo_negative": sum(1 for v, _ in eo if v < 0),
                     "Q_negative": sum(1 for v, _ in eq if v < 0),
                     "Qo_lowest": [(mp.nstr(v, 4), p) for v, p in eo[:3]],
                     "Q_lowest": [(mp.nstr(v, 4), p) for v, p in eq[:3]]})
    # control: the true primes through the same code path
    true_of = lambda n: cw.vonmangoldt(n)
    eo = eigs(blocks_custom(T, D, tab, true_of, pole=False))
    eq = eigs(blocks_custom(T, D, tab, true_of, pole=True))
    control = {"Qo_negative": sum(1 for v, _ in eo if v < 0), "Q_negative": sum(1 for v, _ in eq if v < 0),
               "Qo_lowest": [(mp.nstr(v, 4), p) for v, p in eo[:3]], "Q_lowest": [(mp.nstr(v, 4), p) for v, p in eq[:3]]}
    return {"T": T, "D": D, "dps": dps, "seed": seed, "draws": rows, "true_primes_control": control,
            "time_s": round(time.time() - t0, 1)}


def Phi_deriv(u, k):
    """k-th derivative of Riemann's Phi, termwise and exact: each term is
    P(y) e^{alpha u} e^{-y}, y = pi n^2 e^{2u}, and d/du acts as alpha + 2y (d/dy - 1)."""
    total = mp.mpf(0)
    n = 1
    while True:
        y = mp.pi * n * n * mp.exp(2 * u)
        acc = mp.mpf(0)
        for alpha, coef in ((mp.mpf(9) / 2, 2 * mp.pi ** 2 * n ** 4), (mp.mpf(5) / 2, -3 * mp.pi * n ** 2)):
            # polynomial in y represented by coefficient list; start with constant coef
            poly = [coef]
            for _ in range(k):
                new = [mp.mpf(0)] * (len(poly) + 1)
                for d, c in enumerate(poly):
                    new[d] += alpha * c          # alpha * P
                    if d:
                        new[d] += 2 * d * c      # 2y * P'(y): y^d -> 2 d y^d
                    new[d + 1] -= 2 * c          # -2y * P
                poly = new
            acc += mp.fsum(c * y ** d for d, c in enumerate(poly)) * mp.exp(alpha * u)
        term = acc * mp.exp(-y)
        total += term
        if n > 2 and abs(term) < mp.mpf(10) ** (-mp.mp.dps - 5) * (1 + abs(total)):
            break
        n += 1
    return total


def cluster(T, D, dps, m):
    """Principal-angle cosines between the first m even eigenvectors of Q_a and
    span{Phi_a, Phi''_a, ..., Phi^(2m-2)_a} (window truncations of global null vectors)."""
    mp.mp.dps = dps
    T = mp.mpf(T)
    tab = cw.conv_table(D)
    B = cw.blocks(T, D, tab, pole=True)
    idx, M = B[0]
    E, V = mp.eigsy(M)
    order = sorted(range(len(idx)), key=lambda k: E[k])
    NX = D + 60
    xs, ws = cw.gauss_legendre(NX)
    X = [T * x for x in xs]
    W = [T * w for w in ws]
    BV = [cw.basis_vals(T, D, x) for x in X]
    G = []                                          # even-block coefficients of Phi^(2j)_a
    for j in range(m):
        vals = [Phi_deriv(x, 2 * j) for x in X]
        G.append([mp.fsum(W[q] * vals[q] * BV[q][i] for q in range(NX)) for i in idx])
    # orthonormalize both families (Gram-Schmidt) and take singular values of the cross matrix
    def gs(vecs):
        out = []
        for v in vecs:
            w = list(v)
            for u in out:
                c = mp.fsum(a * b for a, b in zip(w, u))
                w = [a - c * b for a, b in zip(w, u)]
            nrm = mp.sqrt(mp.fsum(a * a for a in w))
            out.append([a / nrm for a in w])
        return out
    U = gs([[V[r, order[k]] for r in range(len(idx))] for k in range(m)])
    P = gs(G)
    Cm = mp.matrix(m, m)
    for i in range(m):
        for j in range(m):
            Cm[i, j] = mp.fsum(a * b for a, b in zip(U[i], P[j]))
    sv = mp.svd_r(Cm, compute_uv=False)
    return {"T": float(T), "D": D, "dps": dps, "m": m,
            "even_eigs": [mp.nstr(E[order[k]], 5) for k in range(m + 1)],
            "principal_cosines": [mp.nstr(s, 12) for s in sv],
            "one_minus_cos2": [mp.nstr(1 - s * s, 4) for s in sv]}


def ff_threshold_multiplicity():
    """Curves over F_5: multiplicity of the eigenvalue 0 of Q^o = Q - Pi on degree windows |m| <= K,
    compared with 2K + 1 - (2g + 2); the threshold of the Ramanujan form is attained there."""
    import numpy as np
    import one_construction_probe as ocp
    rows = []
    for name, coeffs, g in (("y^2 = x^3 + x + 1", [1, 1, 0, 1], 1), ("y^2 = x^5 + x^2 + 1", [1, 0, 1, 0, 0, 1], 2)):
        p = 5
        N1 = ocp.count_points(coeffs, p, 1)
        s1 = p + 1 - N1
        if g == 1:
            poly = [1, -s1, p]
        else:
            N2 = ocp.count_points(coeffs, p, 2)
            s2 = p * p + 1 - N2
            poly = [1, -s1, (s1 * s1 - s2) // 2, -p * s1, p * p]
        al = np.roots(poly)
        for K in (4, 8, 12):
            size, q = 2 * K + 1, float(p)
            s = {k: float(np.real(np.sum(al ** k))) for k in range(1, 2 * K + 1)}
            Q = np.array([[2 * g if m == n else q ** (-abs(m - n) / 2) * s[abs(m - n)] for n in range(size)]
                          for m in range(size)])
            Pi = np.array([[q ** ((m - n) / 2) + q ** ((n - m) / 2) for n in range(size)] for m in range(size)])
            e = np.linalg.eigvalsh(Q - Pi)
            tol = 1e-9 * float(np.max(np.abs(e)))
            rows.append({"curve": name, "genus": g, "K": K, "zero_multiplicity": int(np.sum(np.abs(e) < tol)),
                         "predicted": size - (2 * g + 2), "negative": int(np.sum(e < -tol))})
    return rows


def perturb(T, D, dps, p, deltas):
    """Move the single prime p (and only its first power) from log p to log p + delta;
    count negative eigenvalues of Q^o and Q.  Rigidity versus the near-null cluster."""
    mp.mp.dps = dps
    T = mp.mpf(T)
    tab = cw.conv_table(D)
    base = []
    n = 2
    while mp.log(n) < 2 * T:
        lam = cw.vonmangoldt(n)
        if lam:
            base.append((n, mp.log(n), lam / mp.sqrt(n)))
        n += 1
    rows = []
    for dlt in deltas:
        pts = [(h + (mp.mpf(dlt) if m == p else 0), c) for m, h, c in base]
        eo = eigs(blocks_custom(T, D, tab, None, False, points=pts))
        eq = eigs(blocks_custom(T, D, tab, None, True, points=pts))
        rows.append({"delta": str(dlt), "Qo_negative": sum(1 for v, _ in eo if v < 0),
                     "Q_negative": sum(1 for v, _ in eq if v < 0),
                     "Qo_lowest": [mp.nstr(v, 4) for v, _ in eo[:4]], "Q_lowest": [mp.nstr(v, 4) for v, _ in eq[:4]]})
    return {"T": float(T), "D": D, "dps": dps, "moved_prime": p, "rows": rows}


if __name__ == "__main__":
    mode = sys.argv[1]
    if mode == "PERTURB":
        T, D, dps, p = float(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5])
        deltas = ["0", "1e-45", "1e-40", "1e-35", "1e-30", "1e-20", "1e-10", "1e-3"]
        res = perturb(T, D, dps, p, deltas)
        json.dump(res, open(f"perturb_T{T:.4f}_D{D}_p{p}.json", "w"), indent=1)
        print(json.dumps(res, indent=1))
    if mode == "CLUSTER":
        T, D, dps, m = float(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5])
        res = cluster(T, D, dps, m)
        json.dump(res, open(f"cluster_T{T:.4f}_D{D}_m{m}.json", "w"), indent=1)
        print(json.dumps(res, indent=1))
    if mode == "SPECTRUM":
        T, D, dps = float(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4])
        res = spectrum(T, D, dps)
        json.dump(res, open(f"spectrum_T{T:.4f}_D{D}.json", "w"), indent=1)
        print(json.dumps(res, indent=1))
    elif mode == "CRAMER":
        T, D, dps, draws, seed = float(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5]), int(sys.argv[6])
        res = cramer(T, D, dps, draws, seed)
        json.dump(res, open(f"cramer_T{T:.4f}_D{D}_s{seed}.json", "w"), indent=1)
        print(json.dumps(res, indent=1))
    elif mode == "COLLECT":
        d = sys.argv[2]
        load = lambda pat: [json.load(open(f)) for f in sorted(glob.glob(os.path.join(d, pat)))]
        out = {"description": "Log 73: Ramanujan form of the window index. Window runs use the Log 68 assembly; "
                              "Cramer runs at a >= 2 cannot resolve the true-prime control at their precision.",
               "spectra": load("spectrum_*.json"), "cluster": load("cluster_*.json"),
               "perturb": load("perturb_*.json"), "cramer": load("cramer_*.json"),
               "function_field_threshold_multiplicity": ff_threshold_multiplicity()}
        print(json.dumps(out, indent=1))
