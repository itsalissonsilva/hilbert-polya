"""Log 53 verification:
1. Verify the exact differential identity for the theta reproducing kernel L(u, v) of Logs 45/51:
     (partial_u + partial_v) L(u, v) = -(u + v) * k(u) * k(v)
   which directly implies symmetry of D_L: F[phi] |-> F[i*phi'] on the Dirichlet core
   C_0 = {phi in C_c^infty(R) : int phi(u) k(u) du = 0}.
2. Build the finite-dimensional Galerkin matrices (G_ij, A_ij) of (H_L, D_L) purely from
   the Jacobi theta kernel k(u) (no zeta evaluations, no prime sums), solve the Hermitian
   generalized eigenvalue problem A c = lambda G c on the well-conditioned subspace of G,
   and compare the eigenvalues against the actual Riemann zeta zeros +-gamma_k!
3. Check the Log 50 arithmetic specialization parameters (q = 18480, d_0 = 9239).
"""

from __future__ import annotations

import math
import numpy as np
from numpy.polynomial.legendre import leggauss
import mpmath as mp


def k_theta(x: np.ndarray | float, n_max: int = 8) -> np.ndarray | float:
    """Exact even arithmetic theta kernel k(u) = sum_{n>=1} e^{|u|/2} (4 Y^2 - 6 Y) e^{-Y}, Y = pi n^2 e^{2|u|}."""
    ax = np.abs(x)
    e2 = np.exp(2.0 * ax)
    eh = np.exp(0.5 * ax)
    out = np.zeros_like(ax, dtype=np.float64)
    for n in range(1, n_max + 1):
        Y = math.pi * (n * n) * e2
        # Avoid overflow in exp(-Y) when Y is huge
        mask = Y < 700.0
        if np.ndim(ax) == 0:
            if mask:
                out += eh * (4.0 * Y * Y - 6.0 * Y) * math.exp(-float(Y))
        else:
            Ym = Y[mask]
            out[mask] += eh[mask] * (4.0 * Ym * Ym - 6.0 * Ym) * np.exp(-Ym)
    return float(out) if np.ndim(ax) == 0 else out


def L_kernel_matrix(u_grid: np.ndarray, v_grid: np.ndarray, n_quad: int = 120, t_max: float = 2.0) -> np.ndarray:
    """Compute L(u_i, v_j) = 2 int_{|u+v|/2}^{t_max} t k(t + (u-v)/2) k(t - (u-v)/2) dt."""
    gx, gw = leggauss(n_quad)
    # Map [-1, 1] -> [0, 1]
    s01 = 0.5 * (gx + 1.0)
    w01 = 0.5 * gw
    U = u_grid[:, None]
    V = v_grid[None, :]
    a = 0.5 * np.abs(U + V)
    d = 0.5 * (U - V)
    span = np.maximum(t_max - a, 0.0)
    # Shape (Nu, Nv, n_quad)
    t = a[:, :, None] + span[:, :, None] * s01[None, None, :]
    integrand = 2.0 * t * k_theta(t + d[:, :, None]) * k_theta(t - d[:, :, None])
    return np.sum(integrand * w01[None, None, :], axis=2) * span


def main() -> None:
    # 0. Verify Log 50 specialization parameters
    q, d0 = 18480, 9239
    print(f"Log 50 parameters: q={q}, q%8={q%8}, d0={d0}, d0%8={d0%8}, gcd(d0,q)={math.gcd(d0, q)}", flush=True)

    # 1. Verify (partial_u + partial_v) L(u, v) = -(u + v) k(u) k(v)
    h = 1e-6
    pts = [(-0.4, 0.25), (0.15, 0.6), (-0.7, -0.3), (0.0, 0.5)]
    max_id_err = 0.0
    print("\nDifferential identity check: (d_u + d_v) L(u, v) = -(u + v) k(u) k(v):", flush=True)
    for u, v in pts:
        Lp = L_kernel_matrix(np.array([u + h]), np.array([v + h]))[0, 0]
        Lm = L_kernel_matrix(np.array([u - h]), np.array([v - h]))[0, 0]
        lhs = (Lp - Lm) / (2.0 * h)
        rhs = -(u + v) * k_theta(u) * k_theta(v)
        err = abs(lhs - rhs) / max(abs(rhs), 1e-15)
        max_id_err = max(max_id_err, err)
        print(f"  (u,v)=({u:+.2f},{v:+.2f}): lhs={lhs:+.10e}, rhs={rhs:+.10e}, rel_err={err:.2e}", flush=True)

    # 2. Galerkin discretization of (H_L, D_L) on Dirichlet core C_0
    # Use smooth compact-support-like Gaussian-windowed Fourier/Chebyshev modes on [-1.5, 1.5],
    # projected orthogonally to k(u) in L^2 so int phi_j(u) k(u) du = 0 to machine precision!
    U_max = 1.6
    N_grid = 220
    gx, gw = leggauss(N_grid)
    u = U_max * gx
    wu = U_max * gw

    ku = k_theta(u)
    L_mat = L_kernel_matrix(u, u, n_quad=100, t_max=2.1)
    # Check symmetry & PSD of L_mat (weighted by quadrature)
    W_sqrt = np.sqrt(wu)
    L_sym = (W_sqrt[:, None] * L_mat) * W_sqrt[None, :]
    evals_L = np.linalg.eigvalsh(L_sym)
    print(f"\nTheta kernel L(u,v) grid spectrum: max={evals_L[-1]:.6e}, min={evals_L[0]:.3e}", flush=True)

    # Build oscillatory basis of C_0: cos(w_m u) and sin(w_m u) windowed by exp(-alpha * u^2),
    # projected orthogonally to k(u) so int phi_j(u) k(u) du = 0 to machine precision!
    alpha = 1.2
    freqs = np.linspace(0.0, 42.0, 22)
    Phi_list = []
    dPhi_list = []
    w_env = np.exp(-alpha * u * u)
    denom_c = float(np.sum(wu * w_env * ku))
    for w in freqs:
        for is_sin in (False, True):
            if is_sin and w == 0.0:
                continue
            trig = np.sin(w * u) if is_sin else np.cos(w * u)
            dtrig = (w * np.cos(w * u)) if is_sin else (-w * np.sin(w * u))
            c_m = float(np.sum(wu * trig * w_env * ku)) / denom_c
            raw = (trig - c_m) * w_env
            draw = (dtrig - 2.0 * alpha * u * (trig - c_m)) * w_env
            norm = math.sqrt(float(np.sum(wu * raw * raw)))
            if norm > 1e-12:
                Phi_list.append(raw / norm)
                dPhi_list.append(draw / norm)
    Phi = np.array(Phi_list, dtype=np.float64)
    dPhi = np.array(dPhi_list, dtype=np.float64)
    M = Phi.shape[0]

    # Verify Dirichlet condition int phi_m k du = 0
    max_moment = max(abs(float(np.sum(wu * Phi[j] * ku))) for j in range(M))
    print(f"Dirichlet core C_0 max |int phi_j k du| = {max_moment:.2e}", flush=True)

    # Assemble Gram matrix G_ij = <F[phi_i], F[phi_j]>_L and operator matrix A_ij = <F[i*phi_i'], F[phi_j]>_L
    # Note: <F[i*phi_i'], F[phi_j]> = i * int int phi_i'(u) phi_j(v) L(u, v) du dv
    WPhi = Phi * wu[None, :]
    WdPhi = dPhi * wu[None, :]
    G = WPhi @ L_mat @ WPhi.T
    A = 1j * (WdPhi @ L_mat @ WPhi.T)
    herm_err = np.linalg.norm(A - A.conj().T) / np.linalg.norm(A)
    print(f"Hermiticity check ||A - A*|| / ||A|| = {herm_err:.2e}", flush=True)

    # Project onto the well-conditioned subspace of G (eigenvalues > 1e-13 * max)
    g_vals, g_vecs = np.linalg.eigh(G)
    keep = g_vals > 1e-13 * g_vals[-1]
    k_dim = int(np.sum(keep))
    V_keep = g_vecs[:, keep] / np.sqrt(g_vals[keep])[None, :]
    H_eff = V_keep.conj().T @ A @ V_keep
    H_eff = 0.5 * (H_eff + H_eff.conj().T)
    lam = np.linalg.eigvalsh(H_eff)
    pos_lam = sorted([x for x in lam if x > 1.0])

    # Compare against actual first few Riemann zeta zeros
    print(f"\nGeneralized eigenvalues of D_L (subspace dim={k_dim}, built ONLY from theta kernel k(u)):", flush=True)
    for idx, val in enumerate(pos_lam[:6], start=1):
        g_true = float(mp.im(mp.zetazero(idx)))
        print(f"  mode {idx}: lambda_theta = {val:11.6f}  vs  gamma_{idx} = {g_true:11.6f}  (rel_err = {abs(val - g_true)/g_true:.3e})", flush=True)


if __name__ == "__main__":
    main()
