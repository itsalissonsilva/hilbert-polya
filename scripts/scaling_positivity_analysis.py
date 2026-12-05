"""Step 4 analysis: Scaling bottlenecks of Weil positivity certificates and quadratic-form bounds.

Investigates:
1. Exact operator norm Lambda_L = ||P_L||_{L^2(-L, L)} of the compressed prime-translation operator
   (P_L f)(u) = sum_{n < e^{2L}} (Lambda(n)/sqrt(n)) (f(u - log n) 1_{[-L,L]} + f(u + log n) 1_{[-L,L]})
   vs Zhu's pointwise comb mass A_L = 2 sum Lambda(n)/sqrt(n) and the proved Schur bound M_L^{Schur} = A_L/2,
   across X = 3, 4, 5, 7, 8, 9, 11, 16, 32, 64, 128.
2. Spectral structure of P_L (even and odd sectors): alignment of top eigenvector with the pole vector
   cosh(u/2) / sinh(u/2), and the second eigenvalue on the pole-orthogonal complement.
3. Exact PNT-canceled operator K_pole - P_L: norm of the smooth remainder vs high-frequency Kronecker
   resonance wavepackets f(u) = exp(i t_k u) phi(u), establishing the quantitative obstruction to scaling
   via any frequency-tail coercivity bound without arithmetic Diophantine/zero-free input.
4. Direct comparison of Zhu's Sec 7 last-dip frequency T_dip(beta*) vs T_1 = 2 pi exp(A_L) and
   T_quad = 2 pi exp(Lambda_L) for X = 5, 7, 8, 9, 11, 13, 16.
5. Physical-space and frequency-space anatomy of the near-null ground state of Q at 2L = 1.6 and log 7,
   including the boundary-jump coupling ||P_L f_0 - Pi_{V_N} P_L f_0||_2 obstruction when splitting in
   physical space instead of frequency space.
"""

from __future__ import annotations

import json
import math
import time
from pathlib import Path

import numpy as np
from scipy.linalg import eigh
from scipy.special import digamma, spherical_jn


def mangoldt_float(n: int) -> float:
    p = 2
    while p * p <= n:
        if n % p == 0:
            m = n
            while m % p == 0:
                m //= p
            return math.log(p) if m == 1 else 0.0
        p += 1
    return math.log(n)


def prime_comb(X: float):
    """All prime powers 2 <= n < X (strict)."""
    out = []
    n = 2
    while n < X - 1e-12:
        lam = mangoldt_float(n)
        if lam > 0:
            out.append((n, lam / math.sqrt(n), math.log(n)))
        n += 1
    return out


def schur_bound_exact(L: float, cmb: list[tuple[int, float, float]]) -> tuple[float, float, float]:
    """Compute EXACT sup_{u in [-L, L]} (psi_{1/2}(e^{L+u}) + psi_{1/2}(e^{L-u})),
    together with value at u=0 and u=L (= A_L / 2).
    """
    # Breakpoints of u where L + u = log n or L - u = log n
    pts = {-L, 0.0, L}
    for _, _, lg in cmb:
        for u in (lg - L, L - lg):
            if -L <= u <= L:
                pts.add(u)
    spts = sorted(pts)
    # Test midpoints of every open interval between breakpoints
    best = 0.0
    for a, b in zip(spts[:-1], spts[1:]):
        u = 0.5 * (a + b)
        val = sum(w for _, w, lg in cmb if lg < L + u) + sum(w for _, w, lg in cmb if lg < L - u)
        if val > best:
            best = val
    at_0 = 2.0 * sum(w for _, w, lg in cmb if lg < L)
    at_L = sum(w for _, w, lg in cmb)  # = A_L / 2
    return best, at_0, at_L


def prime_operator_matrix_grid(L: float, cmb: list[tuple[int, float, float]], M: int = 800):
    """Discretize P_L on L^2(-L, L) using M uniform piecewise-constant cells (exact Galerkin projection
    onto Haar/box basis of width h = 2L/M, so its eigenvalues are exact Rayleigh-Ritz lower bounds on ||P_L||!).
    For two boxes I_i, I_j of width h, <T_tau 1_{I_j}, 1_{I_i}> / h = overlap([a_j+tau, b_j+tau], [a_i, b_i]) / h
    = max(0, 1 - |i - j - tau/h|), which is an EXACT Toeplitz banded matrix!
    """
    h = 2.0 * L / M
    # P_L is symmetric Toeplitz on the uniform box grid!
    row0 = np.zeros(M, dtype=np.float64)
    for _, w, lg in cmb:
        s = lg / h  # shift in cell units
        k0 = int(math.floor(s))
        frac = s - k0
        if 0 <= k0 < M:
            row0[k0] += w * (1.0 - frac)
        if 0 <= k0 + 1 < M:
            row0[k0 + 1] += w * frac
    # Note: for d = |i - j| > 0, both +log n and -log n hit only ONE of (i - j = +d) or (i - j = -d)
    # Wait: check! <P_L e_j, e_i> = sum w * (<T_{lg} e_j, e_i> + <T_{-lg} e_j, e_i>).
    # If i > j (d = i - j > 0): T_{lg} e_j moves right by +lg, hitting i (overlap at d = lg/h);
    # T_{-lg} e_j moves left by -lg, hitting i < j only (0 overlap for i > j unless lg < h, never true since lg >= log 2 >> h)!
    # Check d = 0: lg >= log 2 > h -> 0 overlap!
    # So P_mat[i, j] = row0[|i - j|] EXACTLY!
    idx = np.abs(np.arange(M)[:, None] - np.arange(M)[None, :])
    P_mat = row0[idx]
    return P_mat, h


def analyze_prime_operator_scaling():
    print("=== 1. Exact Prime Operator Norm ||P_L||_{L^2(-L,L)} vs A_L and Schur bound ===")
    rows = []
    for X in [3, 4, 5, 7, 8, 9, 11, 16, 32, 64, 128]:
        L = 0.5 * math.log(X)
        cmb = prime_comb(X)
        A_L = 2.0 * sum(w for _, w, _ in cmb)
        schur_sup, schur_0, schur_L = schur_bound_exact(L, cmb)

        M = 1200 if X <= 32 else 1600
        P_mat, h = prime_operator_matrix_grid(L, cmb, M=M)
        evals, evecs = eigh(P_mat)
        lam_max = float(evals[-1])
        lam_min = float(evals[0])
        lam_2nd_pos = float(evals[-2])
        lam_3rd_pos = float(evals[-3])

        # Check alignment of top eigenvector with cosh(u/2) and bottom with sinh(u/2)
        us = -L + (np.arange(M) + 0.5) * h
        v_cosh = np.cosh(us / 2.0)
        v_cosh /= np.linalg.norm(v_cosh)
        v_sinh = np.sinh(us / 2.0)
        v_sinh /= np.linalg.norm(v_sinh)
        ov_cosh = abs(float(np.dot(evecs[:, -1], v_cosh)))
        ov_sinh = abs(float(np.dot(evecs[:, 0], v_sinh)))

        # Compute P_L norm on orthogonal complement of span{cosh(u/2), sinh(u/2)} (i.e. pole-orthogonal!)
        # Note cosh and sinh are already orthogonal!
        Q_orth = np.eye(M) - np.outer(v_cosh, v_cosh) - np.outer(v_sinh, v_sinh)
        P_orth = Q_orth @ P_mat @ Q_orth
        ev_orth = eigh(P_orth, eigvals_only=True)
        norm_P_orth = float(max(abs(ev_orth[0]), abs(ev_orth[-1])))

        # Compute EXACT norm of PNT-canceled operator K_pole - P_L on L^2(-L, L)
        K_pole = 2.0 * h * np.cosh(np.abs(us[:, None] - us[None, :]) / 2.0)
        D_mat = K_pole - P_mat
        ev_D = eigh(D_mat, eigvals_only=True)
        # Subtract positive e^{-|u-v|/2} too to isolate pure Chebyshev error kernel E_L:
        K_exp_neg = h * np.exp(-np.abs(us[:, None] - us[None, :]) / 2.0)
        E_mat = K_pole - K_exp_neg - P_mat
        ev_E = eigh(E_mat, eigvals_only=True)

        eL = math.exp(L)
        row = {
            "X": X,
            "2L": round(2 * L, 4),
            "e^L": round(eL, 4),
            "A_L": round(A_L, 4),
            "Schur_sup": round(schur_sup, 4),
            "Schur_at_0": round(schur_0, 4),
            "norm_P_L": round(lam_max, 5),
            "min_eig_P_L": round(lam_min, 5),
            "ratio_norm_over_A_L": round(lam_max / A_L, 4),
            "ratio_norm_over_eL": round(lam_max / eL, 4),
            "ov_top_with_cosh": round(ov_cosh, 5),
            "ov_bot_with_sinh": round(ov_sinh, 5),
            "norm_P_pole_orth": round(norm_P_orth, 4),
            "ratio_P_orth_over_eL": round(norm_P_orth / eL, 4),
            "min_eig_Kpole_minus_PL": round(float(ev_D[0]), 4),
            "max_eig_Kpole_minus_PL": round(float(ev_D[-1]), 4),
            "norm_Chebyshev_err_EL": round(float(max(abs(ev_E[0]), abs(ev_E[-1]))), 4),
            "T1_pointwise": f"{2*math.pi*math.exp(A_L):.2e}",
            "T_quad_norm": f"{2*math.pi*math.exp(lam_max):.2e}",
        }
        rows.append(row)
        print(
            f"  X={X:3d} e^L={eL:6.3f} | A_L={A_L:7.4f} Schur={schur_sup:7.4f} ||P_L||={lam_max:7.4f} "
            f"(||P_L||/e^L={lam_max/eL:.3f}, ||P_L||/A_L={lam_max/A_L:.3f}) | ov_cosh={ov_cosh:.4f} | "
            f"||P_orth||={norm_P_orth:6.3f} | ||E_L||={row['norm_Chebyshev_err_EL']:6.3f} | "
            f"T1={row['T1_pointwise']} vs T_quad={row['T_quad_norm']}",
            flush=True,
        )
    return rows


def test_kronecker_wavepacket_obstruction():
    """Verify the Kronecker wavepacket obstruction quantitatively on 2L = log 8:
    Take t_0 = 1550.15 (where cos(t_0 log n) ~ 1 for n in {2,3,4,5,7}) and t_0 = 3099.90,
    and evaluate <P_L f, f>/||f||^2, K_pole(f, f)/||f||^2, and <Omega f, f>/||f||^2
    on the modulated top eigenvector f(u) = exp(i t_0 u) phi_max(u) supported in [-L, L]!
    """
    print("\n=== 2. Kronecker Resonance Wavepacket Test on 2L = log 8 ===")
    L = 0.5 * math.log(8)
    cmb = prime_comb(8)
    M = 1200
    P_mat, h = prime_operator_matrix_grid(L, cmb, M=M)
    evals, evecs = eigh(P_mat)
    phi = evecs[:, -1]  # real even top eigenvector of P_L, ||phi||_2 = 1
    us = -L + (np.arange(M) + 0.5) * h

    out = []
    for t0 in [0.0, 1550.15, 3099.90, 10000.0]:
        # Modulated wavepacket f(u) = exp(i t0 u) phi(u)
        f = np.exp(1j * t0 * us) * phi
        # Prime quadratic form: Re sum w_n <T_{lg} f, f> * 2
        # Note <T_{lg} f, f> = e^{-i t0 lg} <T_{lg} phi, phi> -> Re(2 <T_{lg} f, f>) = cos(t0 lg) * <P_n phi, phi>!
        p_val = 0.0
        for _, w, lg in cmb:
            s = lg / h
            k0 = int(math.floor(s))
            frac = s - k0
            # sum_{i} phi[i] * ((1-frac) phi[i-k0] + frac phi[i-k0-1])
            ov = 0.0
            if k0 < M:
                ov += (1.0 - frac) * float(np.dot(phi[k0:], phi[: M - k0]))
            if k0 + 1 < M:
                ov += frac * float(np.dot(phi[k0 + 1 :], phi[: M - k0 - 1]))
            p_val += 2.0 * w * math.cos(t0 * lg) * ov

        # Pole term: 2 * |int f(u) cosh(u/2) du|^2? For complex f:
        # K_pole(f, f) = 2 Re(F(i/2) conj(F(-i/2))) where F(s) = int f(u) e^{-isu} du?
        # Explicitly: K_pole(u-v) = 2 cosh((u-v)/2) = e^{(u-v)/2} + e^{-(u-v)/2}:
        # <K_pole f, f> = (int f(u) e^{u/2}) conj(int f(v) e^{-v/2}) + conj(...)
        # = 2 Re( (int f(u) e^{u/2} du) * conj(int f(v) e^{-v/2} dv) )!
        # Wait: check for real even f: int f e^{u/2} = int f e^{-u/2} = int f cosh(u/2) -> 2 (int f cosh)^2!
        # Check for real odd f: int f e^{u/2} = -int f e^{-u/2} = int f sinh(u/2) -> -2 (int f sinh)^2!
        # Check with f = exp(i t0 u) phi(u) (phi real even):
        # I_+ = int phi(u) e^{(1/2 + i t0) u} du, I_- = int phi(u) e^{(-1/2 + i t0) u} du = conj(I_+)!
        # So 2 Re(I_+ conj(I_-)) = 2 Re(I_+^2) (WAIT: check! conj(I_-) = int phi(u) e^{(-1/2 - i t0) u} = I_+(-t0)...
        # Actually since phi is even: I_- = int phi(-u) e^{(1/2 - i t0) u} du = conj(I_+)!
        # So I_+ conj(I_-) = I_+^2? Let's compute directly: int int f(u) conj(f(v)) 2 cosh((u-v)/2) du dv
        # = (int f(u) e^{u/2}) * conj(int f(v) e^{-v/2}) + (int f(u) e^{-u/2}) * conj(int f(v) e^{v/2})!
        # Note sqrt(h) is normalization because ||phi||_2 = 1 means f_cont = f / sqrt(h)!
        I_p = float(np.sum(np.real(f * np.exp(us / 2.0)))) * math.sqrt(h) + 1j * float(np.sum(np.imag(f * np.exp(us / 2.0)))) * math.sqrt(h)
        I_m = float(np.sum(np.real(f * np.exp(-us / 2.0)))) * math.sqrt(h) + 1j * float(np.sum(np.imag(f * np.exp(-us / 2.0)))) * math.sqrt(h)
        pole_val = float(np.real(I_p * np.conj(I_m) + I_m * np.conj(I_p)))
        # Exact Omega(t0) estimate for frequency localized near t0
        omega_t0 = float(np.real(digamma(0.25 + 0.5j * t0)) - math.log(math.pi))
        rec = {
            "t0": t0,
            "prime_form_<PL f,f>": round(p_val, 5),
            "norm_PL_unmodulated": round(float(evals[-1]), 5),
            "pole_form_Kpole(f,f)": f"{pole_val:.4e}",
            "Omega(t0)": round(omega_t0, 5),
            "Omega(t0) - prime_form": round(omega_t0 - p_val, 5),
        }
        out.append(rec)
        print(f"  t0={t0:7.2f}: <P_L f,f>={p_val:7.4f} (||P_L||={evals[-1]:.4f}), K_pole={pole_val:+.3e}, Omega(t0)={omega_t0:7.4f}, diff={omega_t0 - p_val:+.4f}")
    return out


def analyze_ground_state_and_coupling():
    """Inspect the near-null ground state of Q at 2L = 1.6 (even Legendre basis, N=200)
    and test the physical-space boundary-jump coupling ||(I - Pi_{V_N}) P_L f_0||_2!
    """
    print("\n=== 3. Ground-State Anatomy & Physical-Space Coupling Test at 2L = 1.6 (L = 0.8) ===")
    L = 0.8
    cmb = prime_comb(math.exp(2 * L))
    # Build float64 matrix of Q on even Legendre modes n = 0, 2, ..., 2*(N-1) with N = 40
    # Wait: even at N = 40 in float64, lambda_min(Q) ~ 1e-16 (at float64 floor), which is plenty
    # to inspect the ground-state shape f_0(x), its boundary value f_0(L), and its P_L jump!
    # Actually let's use N = 30 on L = 0.8 (lambda_min ~ 1e-16) and also L = 0.55 (2L = 1.1, X=3, lambda_min ~ 1e-6)!
    results = {}
    for label, L_val in [("2L=log3 (1.099)", 0.5 * math.log(3)), ("2L=1.6 (L=0.8)", 0.8)]:
        cmb_l = prime_comb(math.exp(2 * L_val))
        N = 40
        modes = [2 * k for k in range(N)]
        # Quadrature on [0, 300] (composite Gauss-Legendre in float64)
        # Note: for Q (not R), we integrate Omega(t) - P_L(t) up to T_q, wait: Omega(t) grows like log t,
        # so for N=40 modes, |j_{2k}(tL)|^2 decays as t^{-2} for t > 2k/L!
        # Let's build R(T#=200) (exact same as Zhu!) in float64 to get the ground vector accurately!
        T = 200.0
        A = 2.0 * sum(w for _, w, _ in cmb_l)
        beta = math.log(T / (2 * math.pi)) - 1.0 / T - A
        # Composite 64-pt GL on 40 panels over [0, 200]
        gx, gw = np.polynomial.legendre.leggauss(64)
        edges = np.linspace(0.0, T, 41)
        ts = []
        ws = []
        for a, b in zip(edges[:-1], edges[1:]):
            ts.append(0.5 * (b - a) * gx + 0.5 * (a + b))
            ws.append(0.5 * (b - a) * gw)
        ts = np.concatenate(ts)
        ws = np.concatenate(ws)
        om = np.real(digamma(0.25 + 0.5j * ts)) - math.log(math.pi)
        Pl_t = np.zeros_like(ts)
        for _, w, lg in cmb_l:
            Pl_t += 2.0 * w * np.cos(ts * lg)
        W_t = ws * (om - Pl_t - beta) / math.pi
        # Build V[k, i] = (-1)^k * 2 sqrt(L*(2k+1/2)) * j_{2k}(t L)
        V = np.zeros((len(ts), N))
        for i, n in enumerate(modes):
            V[:, i] = ((-1) ** (n // 2)) * 2.0 * math.sqrt(L_val * (n + 0.5)) * spherical_jn(n, ts * L_val)
        C = (V * W_t[:, None]).T @ V
        # Pole vector p_n = 2 sqrt(L nu_n) i_n(L/2)
        from scipy.special import spherical_in
        p = np.array([2.0 * math.sqrt(L_val * (n + 0.5)) * spherical_in(n, L_val / 2.0) for n in modes])
        R = beta * np.eye(N) + 2.0 * np.outer(p, p) + C
        ev, evec = eigh(R)
        v0 = evec[:, 0]

        # Evaluate f0(x) = sum c_k T_{2k}(x) on a fine grid x in [-L, L]
        M = 2000
        xs = np.linspace(-L_val, L_val, M)
        from numpy.polynomial.legendre import legval
        # T_n(x) = sqrt((n+1/2)/L) P_n(x/L)
        coeffs_leg = np.zeros(2 * N)
        for i, n in enumerate(modes):
            coeffs_leg[n] = v0[i] * math.sqrt((n + 0.5) / L_val)
        f0 = legval(xs / L_val, coeffs_leg)
        f0_end = abs(float(f0[-1]))
        f0_max = float(np.max(np.abs(f0)))

        # Compute P_L f0 on [-L, L] and its projection onto V_N vs V_N^perp!
        Pf0 = np.zeros_like(xs)
        for _, w, lg in cmb_l:
            for sgn in (-1.0, 1.0):
                xu = xs + sgn * lg
                mask = (xu >= -L_val) & (xu <= L_val)
                Pf0[mask] += w * legval(xu[mask] / L_val, coeffs_leg)
        # L2 norms via trapezoidal / midpoint
        dx = 2.0 * L_val / (M - 1)
        norm_Pf0 = math.sqrt(float(np.trapezoid(Pf0**2, xs)))
        # Project Pf0 onto V_N (even Legendre modes 0..2(N-1)):
        proj_c = np.zeros(N)
        for i, n in enumerate(modes):
            c_n = np.zeros(n + 1)
            c_n[n] = math.sqrt((n + 0.5) / L_val)
            Tn = legval(xs / L_val, c_n)
            proj_c[i] = float(np.trapezoid(Pf0 * Tn, xs))
        norm_proj = float(np.linalg.norm(proj_c))
        tail_norm = math.sqrt(max(0.0, norm_Pf0**2 - norm_proj**2))

        # Also test how fast ||(I - Pi_{V_N}) P_L f0||_2 decays as N_cut = 10, 20, 40, 80, 160!
        tail_by_Ncut = {}
        for Nc in [10, 20, 40, 80, 160]:
            p_sq = 0.0
            for k in range(Nc):
                n = 2 * k
                c_n = np.zeros(n + 1)
                c_n[n] = math.sqrt((n + 0.5) / L_val)
                Tn = legval(xs / L_val, c_n)
                ip = float(np.trapezoid(Pf0 * Tn, xs))
                p_sq += ip * ip
            tail_by_Ncut[Nc] = round(math.sqrt(max(0.0, norm_Pf0**2 - p_sq)), 6)

        info = {
            "L": round(L_val, 5),
            "lambda_min_R_float64": f"{ev[0]:.4e}",
            "f0_at_boundary_ratio_|f0(L)|/max|f0|": round(f0_end / f0_max, 5),
            "||P_L f0||_2": round(norm_Pf0, 5),
            "||(I - Pi_{V_N}) P_L f0||_2 by N_cut": tail_by_Ncut,
        }
        results[label] = info
        print(f"  {label}: lam_min={ev[0]:.3e}, |f0(L)|/max|f0|={f0_end/f0_max:.4f}, ||P_L f0||_2={norm_Pf0:.4f}")
        print(f"    ||(I - Pi_{{V_N}}) P_L f0||_2 by N_cut: {tail_by_Ncut}")
    return results


if __name__ == "__main__":
    out_path = Path("data/scaling_positivity_analysis.json")
    out_path.parent.mkdir(parents=True, exist_ok=True)
    res = {
        "prime_operator_scaling": analyze_prime_operator_scaling(),
        "kronecker_wavepacket_obstruction_log8": test_kronecker_wavepacket_obstruction(),
        "ground_state_and_physical_coupling": analyze_ground_state_and_coupling(),
    }
    out_path.write_text(json.dumps(res, indent=2), encoding="utf-8")
    print("\nSaved to", out_path)
