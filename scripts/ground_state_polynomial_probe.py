"""Log 74 probe: the lowest eigenvector of the window Weil form as p_a(i d/dx) Phi.

Suzuki's conjecture (1.2) (arXiv:2606.09096) says that the lowest eigenfunction v_a of the window
form A_a on L^2(-a, a), suitably normalized, has Fourier transform converging to xi(1/2 + iz) = Xi(z).
Log 73 found that the bottom even eigenvectors span the window truncations of Phi, Phi'', Phi'''', ...
up to tiny principal angles.  Each g_j = Phi^(2j) is a global null vector with transform
(-1)^j z^(2j) Xi(z).  So if

    v_a  ~  sum_j c_j g_j  restricted to [-a, a],

then v_a^(z) ~ p_a(z) Xi(z) with p_a(z) = sum_j (-1)^j c_j z^(2j), and (1.2) is the statement that
p_a(z)/p_a(0) -> 1 locally uniformly.  This probe measures, on each window:

  projection  ||v_a - P_m v_a||^2 onto span{g_0, ..., g_{m-1}} (restricted), m = 1..M;
  polynomial  r_j = (-1)^j c_j / c_0, so p_a(z)/p_a(0) = 1 + r_1 z^2 + r_2 z^4 + ...;
              its zeros in z;
  Ritz        the lowest Rayleigh quotient of Q_a on the same span, against lambda_1;
  edge        the coefficients that make sum c_j g_j vanish at x = +-a (value; value and slope);
  Fourier     v^(z)/v^(0) - Xi(z)/Xi(0)  and  v^(z)/v^(0) - [p_a(z)/p_a(0)] Xi(z)/Xi(0)
              at real z and on the lines Im z = 0.25, 0.45 inside the critical strip.

Uses the Log 68 assembly (connes_window_bottom_probe) and the termwise-exact Phi derivatives of
Log 73 (ramanujan_window_probe).  Zeta zeros are not read from disk; Xi is evaluated from xi.
Convention: f^(z) = int f(x) e^{izx} dx, so (f')^ = -iz f^.

Usage:
  python scripts/ground_state_polynomial_probe.py RUN a D dps M OUTDIR
  python scripts/ground_state_polynomial_probe.py COLLECT DIR   -> merged JSON to stdout
"""
import glob
import json
import os
import sys
import time

import mpmath as mp

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import connes_window_bottom_probe as cw  # noqa: E402
from ramanujan_window_probe import Phi_deriv  # noqa: E402


def Xi_c(z):
    """Xi(z) = xi(1/2 + iz) for complex z (ratios only are used, so the normalization of Phi drops out)."""
    s = mp.mpf(1) / 2 + 1j * mp.mpc(z)
    return s * (s - 1) / 2 * mp.pi ** (-s / 2) * mp.gamma(s / 2) * mp.zeta(s)


def dot(a, b):
    return mp.fsum(x * y for x, y in zip(a, b))


def run(T, D, dps, M):
    mp.mp.dps = dps
    T = mp.mpf(T)
    t0 = time.time()
    tab = cw.conv_table(D)
    B = cw.blocks(T, D, tab, pole=True)
    idx, Mx = B[0]
    n = len(idx)
    E, V = mp.eigsy(Mx)
    order = sorted(range(n), key=lambda k: E[k])
    lam = [E[order[k]] for k in range(min(6, n))]
    v = [V[r, order[0]] for r in range(n)]
    t_assembly = time.time() - t0

    # quadrature on [-T, T]
    NX = D + 120
    xs, ws = cw.gauss_legendre(NX)
    X = [T * x for x in xs]
    W = [T * w for w in ws]
    BV = [cw.basis_vals(T, D, x) for x in X]

    # even-block coefficients of g_j = Phi^(2j) restricted to the window, j < M
    G, gnorm, proj_resid = [], [], []
    for j in range(M):
        vals = [Phi_deriv(x, 2 * j) for x in X]
        full = [mp.fsum(W[q] * vals[q] * BV[q][i] for q in range(NX)) for i in range(D)]
        l2 = mp.fsum(W[q] * vals[q] ** 2 for q in range(NX))
        proj_resid.append(mp.nstr((l2 - mp.fsum(c * c for c in full)) / l2, 3))
        coeff = [full[i] for i in idx]
        nr = mp.sqrt(dot(coeff, coeff))
        G.append([c / nr for c in coeff])          # normalized family for the linear algebra
        gnorm.append(nr)
    b = [dot(v, g) for g in G]
    if b[0] < 0:
        v = [-x for x in v]
        b = [-x for x in b]
    Gram = mp.matrix([[dot(G[j], G[k]) for k in range(M)] for j in range(M)])
    MG = [Mx * mp.matrix(G[k]) for k in range(M)]
    QG = mp.matrix([[mp.fsum(G[j][p] * MG[k][p] for p in range(n)) for k in range(M)] for j in range(M)])

    rows = []
    for m in range(1, M + 1):
        Gm = Gram[0:m, 0:m]
        bm = mp.matrix(b[:m])
        ch = mp.lu_solve(Gm, bm)                    # coefficients in the normalized family
        resid = 1 - mp.fsum(ch[j] * b[j] for j in range(m))
        c = [ch[j] / gnorm[j] for j in range(m)]    # coefficients of the g_j themselves
        r = [(-1) ** j * c[j] / c[0] for j in range(m)]
        # zeros of p_a: roots in w = z^2 of 1 + r_1 w + ... + r_{m-1} w^{m-1}
        zs = []
        if m >= 2:
            ws_ = mp.polyroots([r[j] for j in reversed(range(m))], maxsteps=200, extraprec=4 * dps)
            for w_ in ws_:
                zz = mp.sqrt(mp.mpc(w_))
                zs.append(mp.nstr(zz, 6))
        # Ritz: lowest generalized eigenvalue of (QG_m, Gram_m)
        L = mp.cholesky(Gm)
        Li = L ** -1
        A = Li * QG[0:m, 0:m] * Li.T
        A = (A + A.T) / 2
        er, vr = mp.eigsy(A)
        kmin = min(range(m), key=lambda k: er[k])
        y = Li.T * vr[:, kmin]
        cr = [y[j] / gnorm[j] for j in range(m)]
        rr = [(-1) ** j * cr[j] / cr[0] for j in range(m)]
        rows.append({"m": m, "one_minus_cos2": mp.nstr(resid, 4),
                     "r": [mp.nstr(x, 8) for x in r[1:]],
                     "p_zeros": zs,
                     "ritz_value": mp.nstr(er[kmin], 5),
                     "ritz_r": [mp.nstr(x, 8) for x in rr[1:]]})

    # edge conditions at x = a: value only (m = 2); value and slope (m = 3)
    d = {k: Phi_deriv(T, k) for k in range(6)}
    edge2 = d[0] / d[2]                             # r_1 = -c_1/c_0 with c_1 = -Phi(a)/Phi''(a)
    Ae = mp.matrix([[d[2], d[4]], [d[3], d[5]]])
    ce = mp.lu_solve(Ae, mp.matrix([-d[0], -d[1]]))
    edge3 = [-ce[0], ce[1]]                         # r_1 = -c_1, r_2 = +c_2 (c_0 = 1)
    lead = (2 * mp.pi * mp.exp(2 * T)) ** -2

    # Fourier tests of (1.2)
    vx = [mp.fsum(v[p] * BV[q][i] for p, i in enumerate(idx)) for q in range(NX)]

    def ft(z):
        return mp.fsum(W[q] * vx[q] * mp.cos(z * X[q]) for q in range(NX))

    v0 = ft(0)
    X0 = Xi_c(0)
    best = rows[-1]
    rbest = [mp.mpf(1)] + [mp.mpf(x) for x in best["r"]]

    def p_ratio(z):
        return mp.fsum(rbest[j] * mp.mpc(z) ** (2 * j) for j in range(len(rbest)))

    pts = [mp.mpf(t) for t in (2, 5, 8, 10, 12, 18, 23, 28, 35)]
    lines = {"real": [mp.mpc(t, 0) for t in pts],
             "Im0.25": [mp.mpc(t, mp.mpf("0.25")) for t in pts],
             "Im0.45": [mp.mpc(t, mp.mpf("0.45")) for t in pts]}
    fourier = {}
    for name, zl in lines.items():
        out = []
        for z in zl:
            vr_ = ft(z) / v0
            xr = Xi_c(z) / X0
            e0 = vr_ - xr
            e1 = vr_ - p_ratio(z) * xr
            out.append({"z": mp.nstr(z, 4), "Xi_ratio_abs": mp.nstr(abs(xr), 4),
                        "err_vs_Xi": mp.nstr(abs(e0), 4), "rel_err_vs_Xi": mp.nstr(abs(e0) / abs(xr), 4),
                        "err_vs_pXi": mp.nstr(abs(e1), 4), "rel_err_vs_pXi": mp.nstr(abs(e1) / abs(xr), 4)})
        fourier[name] = out

    return {"T": float(T), "D": D, "dps": dps, "M": M,
            "lambda_even": [mp.nstr(x, 5) for x in lam],
            "family_projection_residual_rel": proj_resid,
            "family_norms": [mp.nstr(x, 5) for x in gnorm],
            "rows": rows,
            "edge_value_r1": mp.nstr(edge2, 8),
            "edge_value_slope_r1_r2": [mp.nstr(x, 8) for x in edge3],
            "leading_asymptotic_(2pi e^2a)^-2": mp.nstr(lead, 6),
            "fourier": fourier,
            "assembly_s": round(t_assembly, 1), "time_s": round(time.time() - t0, 1)}


if __name__ == "__main__":
    mode = sys.argv[1]
    if mode == "RUN":
        T, D, dps, M, outdir = float(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5]), sys.argv[6]
        res = run(T, D, dps, M)
        with open(os.path.join(outdir, f"gsp_T{T:.4f}_D{D}.json"), "w") as fh:
            json.dump(res, fh, indent=1)
        print(json.dumps(res, indent=1))
    elif mode == "COLLECT":
        files = sorted(glob.glob(os.path.join(sys.argv[2], "gsp_*.json")))
        runs = [json.load(open(f)) for f in files]
        runs.sort(key=lambda r: (r["T"], r["D"]))
        mp.mp.dps = 30
        for r in runs:
            # Cumulants of p_a(z)/p_a(0) = 1 + r_1 z^2 + r_2 z^4 + ... (from the largest m):
            # log p = k_1 z^2 + k_2 z^4 + k_3 z^6 + ...
            rr = [mp.mpf(x) for x in r["rows"][-1]["r"]]
            r1, r2, r3 = rr[0], rr[1], rr[2]
            k1, k2, k3 = r1, r2 - r1 ** 2 / 2, r3 - r1 * r2 + r1 ** 3 / 3
            r["cumulants_k1_k2_k3"] = [mp.nstr(k1, 6), mp.nstr(k2, 4), mp.nstr(k3, 4)]
            r["k1_times_e^2a"] = mp.nstr(k1 * mp.exp(2 * mp.mpf(r["T"])), 6)
            # Gaussian test on the real line: v^/v^(0) = (1 + relXi) Xi/Xi(0) there (the sign of
            # v^/Xi - 1 is that of p_a - 1 > 0, since |v^ - p Xi| << |p - 1| |Xi| at every point listed)
            g = []
            for row in r["fourier"]["real"]:
                t = mp.mpf(row["z"].split("+")[0].strip("( "))
                ratio = 1 + mp.mpf(row["rel_err_vs_Xi"])
                g.append({"t": float(t), "v_over_Xi": mp.nstr(ratio, 6),
                          "vs_exp_k1": mp.nstr(ratio / mp.exp(k1 * t ** 2) - 1, 3),
                          "vs_exp_k1_k2": mp.nstr(ratio / mp.exp(k1 * t ** 2 + k2 * t ** 4) - 1, 3)})
            r["gaussian_test_real"] = g
        # least-squares fit k_1 e^{2a} = alpha + beta e^{-2a} on the largest-D run of each window with a cluster
        best = {}
        for r in runs:
            if r["T"] >= 0.69 and (r["T"] not in best or r["D"] > best[r["T"]]["D"]):
                best[r["T"]] = r
        xs = [mp.exp(-2 * mp.mpf(a)) for a in sorted(best)]
        ys = [mp.mpf(best[a]["k1_times_e^2a"]) for a in sorted(best)]
        nfit = len(xs)
        sx, sy = mp.fsum(xs), mp.fsum(ys)
        sxx, sxy = mp.fsum(x * x for x in xs), mp.fsum(x * y for x, y in zip(xs, ys))
        beta = (nfit * sxy - sx * sy) / (nfit * sxx - sx ** 2)
        alpha = (sy - beta * sx) / nfit
        fit = {"windows": sorted(best), "D_used": [best[a]["D"] for a in sorted(best)],
               "alpha": mp.nstr(alpha, 5), "beta": mp.nstr(beta, 4), "4pi_alpha": mp.nstr(4 * mp.pi * alpha, 4),
               "residuals": [mp.nstr(y - alpha - beta * x, 2) for x, y in zip(xs, ys)]}
        print(json.dumps({"k1_fit_alpha_plus_beta_e^-2a": fit,"description": "Log 74: lowest even eigenvector of the window Weil form projected on "
                                         "window truncations of Phi^(2j); polynomial p_a, its cumulants and the "
                                         "Gaussian test; Fourier test of Suzuki's conjecture (1.2).",
                          "script": "scripts/ground_state_polynomial_probe.py", "runs": runs}, indent=1))
