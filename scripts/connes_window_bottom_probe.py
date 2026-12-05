"""Log 68 probe: bottom eigenpairs of the window Weil form and the zeros of their transforms.

The window form is Q_a(f, f) = W(f * f~) on real f supported in [-a, a] (log coordinates),
in the normalization of Log 59 and Log 61 (1):

  Q(f) = 2 M_-(f) M_+(f)                                      pole, M_-+(f) = int e^{-+x/2} f
       + int_0^{2a} [ (C(0) - C(h))/h - 2 J_r(h) C(h) ] dh    archimedean, r = 2a
       + beta_r C(0),  beta_r = -gamma_E - log(2 pi r),  J_r(h) = e^{-h/2}/(1 - e^{-2h}) - 1/(2h)
       - 2 sum_{log n < 2a} Lambda(n) n^{-1/2} C(log n),      C(h) = int f(x) f(x+h) dx.

Basis: orthonormal Legendre phi_i(x) = sqrt((2i+1)/(2a)) P_i(x/a).  The correlations of the basis
come from the Legendre-convolution recurrence (stable only for j <= i; j > i by symmetry):

  conv_{i,j} = P_i * P_j on [-2, 0], a Legendre series in u = x + 1,
  conv_{i,0} = G[P_i],  conv_{i,1} = G[conv_{i,0}] - conv_{i,0},
  conv_{i,j+1} = conv_{i,j-1} + (2j+1) G[conv_{i,j}],   G[g](u) = int_{-1}^u g,
  C_ij(a eta) symmetrized = sqrt((2i+1)(2j+1))/2 (-1)^i conv_ij(-eta)   (i = j mod 2; 0 otherwise).

All non-pole terms then reduce to one weight vector,
  w_k = 2 H_k - 2a int_{-1}^1 J_r(a(1-u)) P_k(u) du - 2 sum Lambda(n) n^{-1/2} P_k(1 - log n / a),
  Q_ij = s_ij <conv_ij, w> + beta_r delta_ij + 2 (-1)^i A_i A_j,   A_i = int e^{-x/2} phi_i.

For each run the probe reports, per parity, the lowest eigenvalues with and without the pole term,
the Perron-Frobenius sign check of the pole-free ground state, the overlaps of cosh(x/2) with the
pole-free even eigenvectors, the window restriction Phi_a of Riemann's Phi (hat Phi = Xi), and the
real zeros of the bottom eigenvector's transform compared with zeta ordinates from mp.zetazero.

Usage:
  python scripts/connes_window_bottom_probe.py RUN a D dps tmax     one run, JSON to stdout
  python scripts/connes_window_bottom_probe.py ALL                  every run of Log 68 (slow)
  python scripts/connes_window_bottom_probe.py COLLECT DIR          merge per-run JSON files
Per-run JSON files are written to the working directory as bottom_T{a:.4f}_D{D}.json.
"""
import glob
import json
import math
import os
import sys
import time

import mpmath as mp

# --------------------------------------------------------------------------- assembly

def vonmangoldt(n):
    for p in range(2, n + 1):
        if n % p == 0:
            m = n
            while m % p == 0:
                m //= p
            return mp.log(p) if m == 1 else mp.mpf(0)
    return mp.mpf(0)


def legendre_vals(kmax, u):
    """[P_0(u), ..., P_kmax(u)]"""
    P = [mp.mpf(1), mp.mpf(u)]
    for k in range(1, kmax):
        P.append(((2 * k + 1) * u * P[k] - k * P[k - 1]) / (k + 1))
    return P[:kmax + 1]


def G(g):
    """Legendre coefficients of int_{-1}^u sum g_k P_k."""
    n = len(g)
    out = [mp.mpf(0)] * (n + 1)
    out[0] += g[0]
    out[1] += g[0]
    for k in range(1, n):
        c = g[k] / (2 * k + 1)
        out[k + 1] += c
        out[k - 1] -= c
    return out


def add(a, b, cb=1):
    n = max(len(a), len(b))
    return [(a[k] if k < len(a) else 0) + cb * (b[k] if k < len(b) else 0) for k in range(n)]


def conv_table(D):
    tab = {}
    for i in range(D):
        Pi = [mp.mpf(0)] * i + [mp.mpf(1)]
        c0 = G(Pi)
        c1 = add(G(c0), c0, -1)
        row = [c0, c1]
        for j in range(1, i):            # stable direction only (j <= i)
            row.append(add(row[j - 1], G(row[j]), 2 * j + 1))
        for j in range(i + 1):
            tab[(i, j)] = row[j]
            tab[(j, i)] = row[j]
    return tab


_GL = {}


def gauss_legendre(n):
    key = (n, mp.mp.dps)
    if key not in _GL:
        xs, ws = [], []
        for k in range(1, n + 1):
            x = mp.cos(mp.pi * (k - mp.mpf(1) / 4) / (n + mp.mpf(1) / 2))
            for _ in range(100):
                P = legendre_vals(n, x)
                dP = n * (x * P[n] - P[n - 1]) / (x * x - 1)
                dx = P[n] / dP
                x -= dx
                if abs(dx) < mp.mpf(10) ** (-mp.mp.dps + 3):
                    break
            P = legendre_vals(n, x)
            dP = n * (x * P[n] - P[n - 1]) / (x * x - 1)
            xs.append(x)
            ws.append(2 / ((1 - x * x) * dP * dP))
        _GL[key] = (xs, ws)
    return _GL[key]


def weights(T, kmax, nq=None):
    T = mp.mpf(T)
    r = 2 * T
    nq = nq or (kmax + 80)
    xs, ws = gauss_legendre(nq)
    w = [mp.mpf(0)] * (kmax + 1)
    H = mp.mpf(0)
    for k in range(kmax + 1):
        if k:
            H += mp.mpf(1) / k
        w[k] = 2 * H
    for x, wt in zip(xs, ws):
        h = T * (1 - x)
        Jr = mp.exp(-h / 2) / (-mp.expm1(-2 * h)) - 1 / (2 * h)
        P = legendre_vals(kmax, x)
        f = -2 * T * wt * Jr
        for k in range(kmax + 1):
            w[k] += f * P[k]
    n = 2
    while mp.log(n) < 2 * T:
        lam = vonmangoldt(n)
        if lam:
            P = legendre_vals(kmax, 1 - mp.log(n) / T)
            f = -2 * lam / mp.sqrt(n)
            for k in range(kmax + 1):
                w[k] += f * P[k]
        n += 1
    beta = -mp.euler - mp.log(2 * mp.pi * r)
    return w, beta


def pole_vec(T, D):
    """A_i = int e^{-x/2} phi_i dx = sqrt((2i+1)/(2T)) T * 2 i_i(-T/2)."""
    T = mp.mpf(T)
    z = T / 2
    out = []
    for i in range(D):
        ii = mp.sqrt(mp.pi / (2 * z)) * mp.besseli(i + mp.mpf(1) / 2, z)   # i_i(T/2)
        out.append(mp.sqrt((2 * i + 1) / (2 * T)) * T * 2 * (-1) ** i * ii)
    return out


def blocks(T, D, tab=None, pole=True):
    tab = tab or conv_table(D)
    w, beta = weights(T, 2 * D + 1)
    a = pole_vec(T, D)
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

# --------------------------------------------------------------------------- probe

def Phi(u):
    """Riemann's Phi, Xi(t) = int Phi(u) e^{itu} du."""
    s = mp.mpf(0)
    n = 1
    while True:
        e2 = mp.exp(2 * u)
        term = (2 * mp.pi**2 * n**4 * mp.exp(9 * u / 2) - 3 * mp.pi * n**2 * mp.exp(5 * u / 2)) * mp.exp(-mp.pi * n * n * e2)
        s += term
        if abs(term) < mp.mpf(10) ** (-mp.mp.dps - 5) * (1 + abs(s)) and n > 1:
            break
        n += 1
    return s


def Xi(t):
    s = mp.mpf(1) / 2 + 1j * t
    return mp.re(s * (s - 1) / 2 * mp.pi ** (-s / 2) * mp.gamma(s / 2) * mp.zeta(s))


def basis_vals(T, D, x):
    P = legendre_vals(D - 1, x / T)
    return [mp.sqrt((2 * i + 1) / (2 * T)) * P[i] for i in range(D)]


def run(T, D, dps, tmax, nzero_ref=60):
    mp.mp.dps = dps
    T = mp.mpf(T)
    t0 = time.time()
    tab = conv_table(D)
    Bp = blocks(T, D, tab, pole=True)
    Bn = blocks(T, D, tab, pole=False)
    out = {"T": float(T), "D": D, "dps": dps, "assembly_s": round(time.time() - t0, 1)}
    eig = {}
    for tag, B in (("pole", Bp), ("nopole", Bn)):
        for par in (0, 1):
            idx, M = B[par]
            E, V = mp.eigsy(M)
            order = sorted(range(len(idx)), key=lambda k: E[k])
            Es = [E[k] for k in order]
            Vs = [[V[r, k] for r in range(len(idx))] for k in order]
            eig[(tag, par)] = (idx, Es, Vs)
            out[f"{tag}_{'even' if par == 0 else 'odd'}_lowest"] = [mp.nstr(e, 6) for e in Es[:4]]
    # Gauss nodes on [-T, T]
    NX = D + 120
    xs, ws = gauss_legendre(NX)
    X = [T * x for x in xs]
    W = [T * w for w in ws]
    BV = [basis_vals(T, D, x) for x in X]
    # Phi_T projection (even)
    ph = [Phi(x) for x in X]
    cphi = [mp.fsum(W[m] * ph[m] * BV[m][i] for m in range(NX)) for i in range(D)]
    idx, Es, Vs = eig[("pole", 0)]
    _, M = Bp[0]
    ce = [cphi[i] for i in idx]
    nrm2 = mp.fsum(c * c for c in ce)
    proj_err = mp.fsum(W[m] * ph[m] ** 2 for m in range(NX)) - mp.fsum(c * c for c in cphi)
    Mc = M * mp.matrix(ce)
    ray = mp.fsum(ce[p] * Mc[p] for p in range(len(ce))) / nrm2
    k = Vs[0]
    overlap = abs(mp.fsum(k[p] * ce[p] for p in range(len(ce)))) / mp.sqrt(nrm2)
    out["Phi_T_rayleigh"] = mp.nstr(ray, 6)
    out["Phi_T_projection_residual"] = mp.nstr(proj_err, 3)
    out["overlap_k_PhiT"] = mp.nstr(overlap, 12)
    out["one_minus_overlap2"] = mp.nstr(1 - overlap ** 2, 4)
    wts = []
    for v, e in zip(Vs[:6], Es[:6]):
        cc = mp.fsum(v[p] * ce[p] for p in range(len(ce))) ** 2 / nrm2
        wts.append((mp.nstr(e, 4), mp.nstr(cc, 4)))
    out["Phi_T_weights_on_lowest_even"] = wts
    # pole-free ground state positivity and overlap criterion
    idn, En, Vn = eig[("nopole", 0)]
    g = Vn[0]
    gx = [mp.fsum(g[p] * BV[m][i] for p, i in enumerate(idn)) for m in range(NX)]
    out["nopole_ground_state_sign_changes"] = sum(1 for m in range(NX - 1) if gx[m] * gx[m + 1] < 0)
    a = pole_vec(T, D)
    cv = [a[i] for i in idn]   # even-index coefficients of e^{-x/2} = those of cosh(x/2)
    out["nopole_even_overlaps_with_cosh"] = [mp.nstr(mp.fsum(v[p] * cv[p] for p in range(len(cv))), 4) for v in Vn[:4]]
    # Fourier transform of k (even) and of Phi_T
    kx = [mp.fsum(k[p] * BV[m][i] for p, i in enumerate(idx)) for m in range(NX)]

    def ft(vals, t):
        return mp.fsum(W[m] * vals[m] * mp.cos(t * X[m]) for m in range(NX))

    def zeros(vals, tmax, dt=mp.mpf('0.05')):
        zs = []
        t = mp.mpf('0.02')
        f0 = ft(vals, t)
        while t < tmax:
            t1 = t + dt
            f1 = ft(vals, t1)
            if f0 * f1 < 0:
                z = mp.findroot(lambda s: ft(vals, s), (t, t1), solver='anderson')
                zs.append(z)
            t, f0 = t1, f1
        return zs

    zk = zeros(kx, tmax)
    zp = zeros(ph, tmax)
    gam = [mp.zetazero(n).imag for n in range(1, nzero_ref + 1)]

    def match(zs):
        rows = []
        for z in zs:
            gnear = min(gam, key=lambda g: abs(g - z))
            rows.append((mp.nstr(z, 12), mp.nstr(abs(z - gnear), 3)))
        return rows

    out["zeros_khat"] = match(zk)
    out["zeros_PhiT_hat"] = match(zp)
    out["khat_at"] = {str(tt): mp.nstr(ft(kx, tt) / ft(kx, 0), 6) for tt in (0, 10, 20, 40, 60)}
    out["Xi_ratio_at"] = {str(tt): mp.nstr(Xi(tt) / Xi(0), 6) for tt in (0, 10, 20, 40, 60)}
    out["time_s"] = round(time.time() - t0, 1)
    return out


# The runs reported in Log 68: (a, D, dps, tmax).  The windows sit just inside the prime thresholds:
# a = 0.3465 < (1/2) log 2 (no primes), 0.5, 0.6931 < log 2 (n = 2, 3), 0.85, 1, 1.2824 < (1/2) log 13.
RUNS = [
    (0.3465, 30, 50, 45), (0.3465, 50, 60, 45), (0.5, 30, 50, 45), (0.5, 50, 60, 45),
    (0.6931, 40, 50, 60), (0.6931, 60, 60, 60),
    (0.85, 50, 60, 45), (0.85, 70, 70, 45), (0.85, 100, 80, 45),
    (1.0, 50, 60, 45), (1.0, 80, 80, 45), (1.0, 110, 100, 45), (1.0, 160, 120, 45),
    (1.2824, 80, 80, 100), (1.2824, 110, 100, 100), (1.2824, 150, 130, 70), (1.2824, 190, 160, 150),
]


def write_run(T, D, dps, tmax):
    res = run(T, D, dps, tmax)
    with open(f"bottom_T{T:.4f}_D{D}.json", "w") as fh:
        json.dump(res, fh, indent=1)
    return res


def collect(directory):
    runs = []
    for f in sorted(glob.glob(os.path.join(directory, "bottom_T*_D*.json"))):
        with open(f) as fh:
            runs.append(json.load(fh))
    runs.sort(key=lambda r: (r["T"], r["D"]))
    summary = []
    best = {}
    for r in runs:
        if r["T"] not in best or r["D"] > best[r["T"]]["D"]:
            best[r["T"]] = r
    for T, r in sorted(best.items()):
        e = [float(x) for x in r["pole_even_lowest"]]
        summary.append({
            "a": T, "D": r["D"], "primes_below": math.exp(2 * T),
            "lambda1_even": e[0], "lambda2_even_over_lambda1": e[1] / e[0],
            "odd_bottom_over_lambda1": float(r["pole_odd_lowest"][0]) / e[0],
            "polefree_even_lowest_two": [float(x) for x in r["nopole_even_lowest"][:2]],
            "polefree_odd_lowest": float(r["nopole_odd_lowest"][0]),
            "polefree_ground_state_sign_changes": r["nopole_ground_state_sign_changes"],
            "cosh_overlap_with_second_polefree_even": float(r["nopole_even_overlaps_with_cosh"][1]),
            "L2_distance_bottom_to_Phi_a": math.sqrt(float(r["one_minus_overlap2"])),
            "Phi_a_rayleigh": float(r["Phi_T_rayleigh"]),
            "khat10_over_khat0": float(r["khat_at"]["10"]), "Xi10_over_Xi0": float(r["Xi_ratio_at"]["10"]),
            "gamma1_error": float(r["zeros_khat"][0][1]),
        })
    return {"description": "Log 68: bottom eigenpairs of the window Weil form Q_a on [-a, a] "
                           "(orthonormal Legendre basis of size D, mpmath at dps digits). "
                           "summary uses the largest D per window; runs holds every run.",
            "script": "scripts/connes_window_bottom_probe.py",
            "summary": summary, "runs": runs}


if __name__ == "__main__":
    mode = sys.argv[1] if len(sys.argv) > 1 else "RUN"
    if mode == "RUN":
        T, D, dps, tmax = float(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), float(sys.argv[5])
        print(json.dumps(write_run(T, D, dps, tmax), indent=1))
    elif mode == "ALL":
        for cfg in RUNS:
            write_run(*cfg)
    elif mode == "COLLECT":
        print(json.dumps(collect(sys.argv[2]), indent=1))
    else:
        raise SystemExit(__doc__)
