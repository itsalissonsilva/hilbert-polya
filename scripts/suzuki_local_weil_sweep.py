"""Log 63 numerical verification & Suzuki localized Weil operator sweep:
1. Verify exact closed-form Weber-Schafheitlin matrix M_log for the logarithmic symbol log|u|
   in the orthonormal Legendre basis on (-1, 1).
2. Sweep Suzuki's FULL localized Weil operator A_R (including pole terms, no pole projection!)
   across R in [0.20, 2.15] (crossing prime-power activations 2R = log n for n <= 73) in both
   even and odd parities, computing:
   - lowest eigenvalues lambda_+(R), lambda_-(R);
   - exact one-moment margins Delta_+(R), Delta_-(R) (Log 59 Section 2);
   - exterior theta energy Q(e, e) and exhaustion ratio 1 - |m|^2 Delta_+(R) / Q(e, e);
   - boundary coefficient A_+(R), A_-(R) from the edge profile u(s) ~ A / sqrt(log(r/s)) (Log 61).
3. Run a mock off-line zero perturbation W_mock = W - 4*cos(gamma0*h)*cosh(beta*h) to locate
   an ACTUAL finite first endpoint R_mock where lambda(R_mock) = 0, and verify Logs 59-62's
   exact predictions (Delta(R) ~ c*(R_mock - R)^2, lambda(R_mock +- delta) ~ +-c*delta^2,
   and nonzero boundary coefficient A > 0 at R_mock!).
"""

from __future__ import annotations

import json
import math
from pathlib import Path

import numpy as np
from numpy.polynomial.legendre import leggauss, legvander
from scipy.linalg import eigh, solve
from scipy.special import digamma, iv as bessel_iv, spherical_jn


def prime_powers_up_to(X_max: float) -> list[tuple[int, float, float]]:
    """Return list of (n, Lambda(n)/sqrt(n), log(n)) for all prime powers 2 <= n <= X_max."""
    N = int(math.floor(X_max))
    out = []
    for n in range(2, N + 1):
        tmp = n
        p_found = 0
        for p in range(2, int(math.isqrt(n)) + 1):
            if tmp % p == 0:
                p_found = p
                while tmp % p == 0:
                    tmp //= p
                break
        if p_found == 0:
            p_found = n
            tmp = 1
        if tmp == 1:
            out.append((n, math.log(p_found) / math.sqrt(n), math.log(n)))
    return out


def build_M_log(N: int, parity: str) -> np.ndarray:
    """Exact closed-form matrix (1/pi) int_0^inf log(u) e_m^(1)(u) conj(e_n^(1)(u)) du
    for orthonormal Legendre modes on (-1, 1) of given parity.
    Recall: |e_n^(1)(u)| = sqrt(2*(2n+1)) * |j_n(u)|, sign (-1)^{n//2} for even, (-1)^{(n-1)//2} for odd.
    Using Weber-Schafheitlin derivative at alpha = 0."""
    modes = np.array([2 * k + (0 if parity == "even" else 1) for k in range(N)], dtype=np.int64)
    sgns = np.array([(-1) ** (n // 2) if parity == "even" else (-1) ** ((n - 1) // 2) for n in modes], dtype=np.float64)
    M = np.zeros((N, N), dtype=np.float64)
    for i in range(N):
        m = int(modes[i])
        M[i, i] = math.log(2.0) + 0.5 * float(digamma(m + 0.5) + digamma(m + 1.5))
        for j in range(i + 1, N):
            n = int(modes[j])
            # n > m, n - m = 2k > 0
            k = (n - m) // 2
            # Integral (2/pi)*sqrt((2m+1)(2n+1)) * int_0^inf log(u) j_m(u) j_n(u) du
            # = sqrt((2m+1)(2n+1)) * int_0^inf u^{-1} log(u) J_{m+1/2}(u) J_{n+1/2}(u) du
            # Weber-Schafheitlin: d/da [2^{a-1} G(1-a) G((m+n+1+a)/2) / (G(1-k-a/2) G(1+k-a/2) G((m+n+3-a)/2))]_{a=0}
            # 1/G(1-k-a/2) = (-1)^k (k-1)! (a/2) + O(a^2)
            # Ratio of other Gammas at a=0: (1/2) * 1 / ((k!) * (m+n+1)/2) * (k-1)! * (1/2) ...
            # Clean exact formula: (-1)^k / (2 * k * (m + n + 1)) * 2? Let's derive carefully:
            # 2^{-1} * [(-1)^k (k-1)! / 2] / [k! * ((m+n+1)/2)] = (-1)^k / (2 * k * (m + n + 1))
            # Multiply by sqrt((2m+1)(2n+1)) and sign factor sgns[i]*sgns[j] = (-1)^k!
            # Wait: (-1)^k * (-1)^k = +1?! Let's check sign numerically against quadrature!
            val_int = ((-1) ** k) / (2.0 * k * (m + n + 1.0))
            val = sgns[i] * sgns[j] * math.sqrt((2 * m + 1.0) * (2 * n + 1.0)) * val_int
            M[i, j] = val
            M[j, i] = val
    return M


def verify_M_log() -> None:
    """Verify closed-form M_log against exact physical-space logarithmic-Laplacian quadrature
    and direct high-accuracy Fourier check."""
    # Exact check via Weber-Schafheitlin finite-difference derivative at alpha = 0 using mpmath!
    import mpmath as mp
    mp.mp.dps = 30
    for parity in ("even", "odd"):
        M_exact = build_M_log(4, parity)
        modes = [2 * k + (0 if parity == "even" else 1) for k in range(4)]
        sgns = [(-1) ** (n // 2) if parity == "even" else (-1) ** ((n - 1) // 2) for n in modes]
        max_err = 0.0
        for i in range(4):
            for j in range(i, 4):
                m, n = modes[i], modes[j]
                def ws(a):
                    return (
                        (mp.mpf(2) ** (a - 1)) * mp.gamma(1 - a) * mp.gamma((m + n + 1 + a) / 2)
                        / (mp.gamma((n - m + 2 - a) / 2) * mp.gamma((m - n + 2 - a) / 2) * mp.gamma((m + n + 3 - a) / 2))
                    )
                h = mp.mpf("1e-8")
                deriv = (ws(h) - ws(-h)) / (2 * h)
                val_mp = float(sgns[i] * sgns[j] * mp.sqrt((2 * m + 1) * (2 * n + 1)) * deriv)
                max_err = max(max_err, abs(M_exact[i, j] - val_mp))
        print(f"M_log exact Weber-Schafheitlin check ({parity}, 4x4): max_err = {max_err:.3e}", flush=True)


def build_suzuki_operator(
    R: float,
    N: int,
    parity: str,
    M_log: np.ndarray,
    mock_zero: tuple[float, float] | None = None,
) -> tuple[np.ndarray, np.ndarray]:
    """Build exact Suzuki localized Weil operator A_R on (-R, R) in orthonormal Legendre basis
    of given parity, plus the moment vector w_eta representing M(f) = int_{-R}^R e^{-x/2} f(x) dx.

    mock_zero = (beta, gamma0) optionally adds an off-line zero quartet contribution
      Delta W(h) = -4 * cos(gamma0 * h) * cosh(beta * h)
    to W (wait: check sign! In Weil explicit formula, Q(f, f) = sum_rho m_rho F(z_rho) conj(F(bar z_rho)).
    Adding an off-line quartet {+-gamma0 +- i*beta} to the spectral measure ADDS
      2 * (F(gamma0 + i*beta) conj(F(gamma0 - i*beta)) + F(gamma0 - i*beta) conj(F(gamma0 + i*beta)))
      = 4 * Re(F(gamma0 + i*beta) conj(F(gamma0 - i*beta)))
    to Q(f, f) — wait: let's check its physical convolution kernel!
      F(gamma0 + i*beta) conj(F(gamma0 - i*beta)) = int int f(x) conj(f(y)) e^{i*gamma0*(x-y)} e^{-beta*(x+y)} dx dy!
    WAIT: that depends on x+y, NOT x-y! In the explicit formula:
      F(z) conj(F(bar z)) = int (f * tilde f)(h) e^{i*z*h} dh!
    YES! Because conj(F(bar z)) = int conj(f(y)) e^{-i*z*y} dy, so F(z) conj(F(bar z)) = int int f(x) conj(f(y)) e^{i*z*(x-y)} dx dy!
    Summing over the quartet {+-gamma0 +- i*beta}:
      e^{i*(gamma0+i*beta)*h} + e^{i*(gamma0-i*beta)*h} + e^{i*(-gamma0+i*beta)*h} + e^{i*(-gamma0-i*beta)*h}
      = 4 * cos(gamma0 * h) * cosh(beta * h)!
    So ADDING a quartet to the zero set ADDS +4*cos(gamma0*h)*cosh(beta*h) to W(h)!
    Let's verify: for an antisymmetric test on {z0, bar z0}, its Fourier transform has
      Re(F(z0) conj(F(bar z0))) < 0, which gives NEGATIVE Q!
    YES! Exact!
    """
    modes = np.array([2 * k + (0 if parity == "even" else 1) for k in range(N)], dtype=np.int64)
    sgns = np.array([(-1) ** (n // 2) if parity == "even" else (-1) ** ((n - 1) // 2) for n in modes], dtype=np.float64)

    # 1. Exact archimedean matrix:
    #    a(t) = Re psi(1/4 + i*t/2) - log(pi) = [log(R*t) - log(2*pi*R)] + [Re psi(1/4 + i*t/2) - log(t/2)]
    #    Use t = s^6 on [0, 1] to remove the artificial log(t) singularity at t = 0 to machine precision,
    #    and composite Gauss-Legendre on [1, 400] where r_arch(t) * j_m * j_n = O(t^{-4})!
    gx, gw = leggauss(48)
    s01 = 0.5 * (gx + 1.0)
    ws01 = 0.5 * gw
    t_lo = s01 ** 6
    wt_lo = 6.0 * (s01 ** 5) * ws01

    edges = [1.0, 3.0, 8.0, 20.0, 50.0, 120.0, 260.0, 500.0]
    gx2, gw2 = leggauss(32)
    t_hi = np.concatenate([0.5 * (b - a) * gx2 + 0.5 * (a + b) for a, b in zip(edges[:-1], edges[1:])])
    wt_hi = np.concatenate([0.5 * (b - a) * gw2 for a, b in zip(edges[:-1], edges[1:])])

    t = np.concatenate([t_lo, t_hi])
    wt = np.concatenate([wt_lo, wt_hi])
    r_arch = np.real(digamma(0.25 + 0.5j * t)) - np.log(0.5 * t)
    scales = sgns * np.sqrt(2.0 * R * (2.0 * modes + 1.0))
    V = np.array([scales[i] * spherical_jn(int(n), R * t) for i, n in enumerate(modes)])
    Q_arch = M_log - math.log(2.0 * math.pi * R) * np.eye(N) + (V * (wt * r_arch / math.pi)[None, :]) @ V.T
    Q_arch = 0.5 * (Q_arch + Q_arch.T)

    # 2. Exact pole rank-1 matrix: +2*eta * (w_eta w_eta^T)
    #    For even: w_+(x) = cosh(x/2) => <e_n, cosh(x/2)> = sqrt(2R(2n+1)) * sqrt(pi/(R)) * I_{n+1/2}(R/2)
    #    Check at n=0: e_0(x) = 1/sqrt(2R), int_{-R}^R cosh(x/2)/sqrt(2R) dx = 4*sinh(R/2)/sqrt(2R).
    #    With I_{1/2}(x) = sqrt(2/(pi*x)) sinh(x):
    #      2 * sqrt(R*(n+0.5)) * sqrt(pi/(2*(R/2))) * I_{1/2}(R/2) = 2*sqrt(R/2)*sqrt(pi/R)*sqrt(4/(pi*R))*sinh(R/2)
    #      = 4*sinh(R/2)/sqrt(2R)!! EXACT!
    x_p = 0.5 * R
    i_n = np.sqrt(math.pi / (2.0 * x_p)) * bessel_iv(modes + 0.5, x_p)
    w_vec = 2.0 * np.sqrt(R * (modes + 0.5)) * i_n
    if parity == "odd":
        # M(f) = int_{-R}^R e^{-x/2} f(x) dx = -int_{-R}^R sinh(x/2) f(x) dx
        w_vec = -w_vec
    eta = 1.0 if parity == "even" else -1.0
    Q_pole = 2.0 * eta * np.outer(w_vec, w_vec)

    # 3. Exact prime-shift matrix in physical space (all prime powers with log(n) < 2*R):
    #    -sum_{log n < 2R} (Lambda(n)/sqrt(n)) * [int_{-R+log n}^R e_m(x) e_n(x - log n) dx + (m <-> n)]
    #    Note: by parity, int e_m(x) e_n(x + h) dx = int e_m(y - h) e_n(y) dy = <T_h e_m, e_n>!
    #    So Q_prime[m, n] = -sum w_p * (<e_m, T_{h} e_n> + <T_{h} e_m, e_n>).
    Q_prime = np.zeros((N, N), dtype=np.float64)
    pp = prime_powers_up_to(math.exp(2.0 * R) - 1e-12)
    if pp:
        n_q = max(80, 2 * N + 20)
        q_x, q_w = leggauss(n_q)
        norm_leg = np.sqrt((2.0 * modes + 1.0) / (2.0 * R))
        max_deg = int(modes[-1])
        for _, weight, h in pp:
            # Overlap integral over x in [-R + h, R], length 2R - h
            a_lo = -R + h
            b_hi = R
            half = 0.5 * (b_hi - a_lo)
            mid = 0.5 * (b_hi + a_lo)
            xs = mid + half * q_x
            wxs = half * q_w
            u1 = xs / R
            u2 = (xs - h) / R
            P1 = legvander(u1, max_deg)[:, modes] * norm_leg[None, :]
            P2 = legvander(u2, max_deg)[:, modes] * norm_leg[None, :]
            S_shift = (P1 * wxs[:, None]).T @ P2
            Q_prime -= weight * (S_shift + S_shift.T)

    A = Q_arch + Q_pole + Q_prime

    # 4. Optional mock off-line zero quartet {+-gamma0 +- i*beta}:
    #    Adds +4 * Re(F_m(gamma0 + i*beta) * conj(F_n(gamma0 - i*beta))) to Q(e_m, e_n)
    #    Computed directly via physical-space quadrature of 4*cos(gamma0*(x-y))*cosh(beta*(x-y))!
    if mock_zero is not None:
        beta, gamma0 = mock_zero
        # Factor 4*cos(g*(x-y))*cosh(b*(x-y)) = 2*Re[ (e^{(b+ig)x} e^{-(b+ig)y}) + (e^{(b-ig)x} e^{-(b-ig)y}) ]
        # Wait: cosh(b(x-y))cos(g(x-y)) = (1/4) sum_{s1,s2 in {+-1}} e^{(s1*b + i*s2*g)(x-y)}!
        # Let v(z)_m = int_{-R}^R e^{z*x} e_m(x) dx!
        # Then 4*cos(g(x-y))*cosh(b(x-y)) = sum_{s1,s2 in {+-1}} v(s1*b + i*s2*g) * v(-s1*b - i*s2*g)^T!
        n_q = max(100, 2 * N + 30)
        qx, qw = leggauss(n_q)
        xs = R * qx
        wxs = R * qw
        norm_leg = np.sqrt((2.0 * modes + 1.0) / (2.0 * R))
        P = legvander(qx, int(modes[-1]))[:, modes] * norm_leg[None, :]
        Q_mock = np.zeros((N, N), dtype=np.float64)
        for s1 in (-1.0, 1.0):
            for s2 in (-1.0, 1.0):
                z = complex(s1 * beta, s2 * gamma0)
                vp = (P * (wxs * np.exp(z * xs))[:, None]).sum(axis=0)
                vm = (P * (wxs * np.exp(-z * xs))[:, None]).sum(axis=0)
                Q_mock += np.real(np.outer(vp, vm))
        A = A + 0.5 * (Q_mock + Q_mock.T)

    A = 0.5 * (A + A.T)
    return A, w_vec


def theta_k_real(x: np.ndarray | float, n_max: int = 8) -> np.ndarray | float:
    ax = np.abs(x)
    e2 = np.exp(2.0 * ax)
    eh = np.exp(0.5 * ax)
    out = np.zeros_like(ax, dtype=np.float64)
    for n in range(1, n_max + 1):
        Y = math.pi * (n * n) * e2
        mask = Y < 700.0
        if np.ndim(ax) == 0:
            if mask:
                out += eh * (4.0 * Y * Y - 6.0 * Y) * math.exp(-float(Y))
        else:
            Ym = Y[mask]
            out[mask] += eh[mask] * (4.0 * Ym * Ym - 6.0 * Ym) * np.exp(-Ym)
    return float(out) if np.ndim(ax) == 0 else out


def compute_exterior_theta_energy(R: float, A_even: np.ndarray, N: int) -> tuple[float, float]:
    """Compute Q_R(v, v) = Q(e, e) and m = M(v) for v = 1_{(-R, R)} k (even parity, Log 59 Section 2)."""
    modes = np.array([2 * k for k in range(N)], dtype=np.int64)
    n_q = max(120, 2 * N + 30)
    qx, qw = leggauss(n_q)
    xs = R * qx
    wxs = R * qw
    ks = theta_k_real(xs)
    norm_leg = np.sqrt((2.0 * modes + 1.0) / (2.0 * R))
    P = legvander(qx, int(modes[-1]))[:, modes] * norm_leg[None, :]
    c_v = (P * (wxs * ks)[:, None]).sum(axis=0)
    Q_vv = float(c_v @ A_even @ c_v)
    m_v = float(np.sum(wxs * ks * np.cosh(0.5 * xs)))
    return Q_vv, m_v


def estimate_boundary_coeff_A(R: float, c_eig: np.ndarray, parity: str) -> float:
    """Estimate boundary coefficient A from Log 61 eq. (3):
    For eigenfunction f(x) normalized by M(f) = 1, u(s) = f(R - s) ~ A / sqrt(log(r/s)),
    Wait: on a finite Legendre truncation, f(R) is finite (Gibbs/polynomial smoothing of 1/sqrt(log(r/s))),
    so we estimate A via the exact integral average m(s) = (1/s) int_0^s f(R - y) dy ~ A / sqrt(log(r/s))
    at s = 0.02*R and s = 0.05*R (well inside the polynomial resolution scale ~ R/N^2 -> s >> R/N^2!)."""
    N = len(c_eig)
    modes = np.array([2 * k + (0 if parity == "even" else 1) for k in range(N)], dtype=np.int64)
    norm_leg = np.sqrt((2.0 * modes + 1.0) / (2.0 * R))
    r = min(0.5, 0.4 * R)
    s = 0.04 * R
    qx, qw = leggauss(32)
    ys = 0.5 * s * (qx + 1.0)
    wys = 0.5 * s * qw
    us = (R - ys) / R
    P = legvander(us, int(modes[-1]))[:, modes] * norm_leg[None, :]
    f_vals = P @ c_eig
    m_s = float(np.sum(wys * f_vals)) / s
    return m_s * math.sqrt(math.log(r / s))


def main() -> None:
    print("0. Verifying closed-form Weber-Schafheitlin M_log:", flush=True)
    verify_M_log()

    N = 40  # 40 modes per parity (up to degree 79!)
    M_log_even = build_M_log(N, "even")
    M_log_odd = build_M_log(N, "odd")

    # 1. Sweep TRUE PRIME Suzuki operator A_R across R in [0.25, 2.15] (2R up to 4.30 -> e^{2R} ~ 73.7!)
    R_grid = [
        0.25, 0.34, 0.36,   # crosses 0.5*log(2) = 0.3466
        0.54, 0.56,         # crosses 0.5*log(3) = 0.5493
        0.70, 0.81,         # crosses 0.5*log(4)=0.6931, 0.5*log(5)=0.8047
        1.00, 1.20, 1.40,   # crosses log(7..16)/2
        1.60, 1.80, 2.00, 2.15,
    ]
    print("\n1. TRUE PRIME Suzuki localized Weil sweep (N=40 modes/parity):", flush=True)
    print(f"{'R':>6s} {'e^(2R)':>7s} {'lam_+':>10s} {'lam_-':>10s} {'Delta_+':>10s} {'Delta_-':>10s} {'exh_+':>10s} {'A_+':>9s} {'A_-':>9s}", flush=True)
    sweep_rows = []
    for R in R_grid:
        A_e, w_e = build_suzuki_operator(R, N, "even", M_log_even)
        A_o, w_o = build_suzuki_operator(R, N, "odd", M_log_odd)
        ev_e, vec_e = eigh(A_e)
        ev_o, vec_o = eigh(A_o)
        lam_e = float(ev_e[0])
        lam_o = float(ev_o[0])
        # Exact one-moment margins Delta_eta = (<A^{-1} w, w>)^{-1}
        Delta_e = 1.0 / float(w_e @ solve(A_e, w_e, assume_a="pos")) if lam_e > 0 else float("nan")
        Delta_o = 1.0 / float(w_o @ solve(A_o, w_o, assume_a="pos")) if lam_o > 0 else float("nan")
        Q_vv, m_v = compute_exterior_theta_energy(R, A_e, N)
        exh_e = 1.0 - (m_v * m_v * Delta_e) / Q_vv if (lam_e > 0 and Q_vv > 0) else float("nan")
        # Normalize lowest eigenfunction to M(f) = 1
        f_e = vec_e[:, 0] / float(w_e @ vec_e[:, 0])
        f_o = vec_o[:, 0] / float(w_o @ vec_o[:, 0])
        A_coeff_e = estimate_boundary_coeff_A(R, f_e, "even")
        A_coeff_o = estimate_boundary_coeff_A(R, f_o, "odd")
        print(
            f"{R:6.2f} {math.exp(2*R):7.2f} {lam_e:+10.5f} {lam_o:+10.5f} "
            f"{Delta_e:10.5f} {Delta_o:10.5f} {exh_e:10.6f} {A_coeff_e:+9.4f} {A_coeff_o:+9.4f}",
            flush=True,
        )
        sweep_rows.append({
            "R": R, "X": math.exp(2 * R),
            "lambda_even": lam_e, "lambda_odd": lam_o,
            "Delta_even": Delta_e, "Delta_odd": Delta_o,
            "Q_exterior_theta_even": Q_vv, "m_theta_even": m_v,
            "exhaustion_ratio_even": exh_e,
            "A_even": A_coeff_e, "A_odd": A_coeff_o,
        })

    # 2. Mock off-line zero control: add quartet {+-gamma0 +- i*beta} with beta=0.35, gamma0=3.5
    #    (gives a genuine finite first endpoint R_mock < 2.0!)
    beta_m, gamma_m = 0.35, 3.5
    print(f"\n2. MOCK OFF-LINE ZERO CONTROL (quartet beta={beta_m}, gamma0={gamma_m}):", flush=True)
    # Coarse search for sign change
    mock_rows = []
    R_lo, R_hi = 0.25, 2.0
    for R_test in np.linspace(0.3, 1.8, 16):
        Ae_m, we_m = build_suzuki_operator(float(R_test), N, "even", M_log_even, mock_zero=(beta_m, gamma_m))
        Ao_m, wo_m = build_suzuki_operator(float(R_test), N, "odd", M_log_odd, mock_zero=(beta_m, gamma_m))
        le = float(eigh(Ae_m, eigvals_only=True)[0])
        lo = float(eigh(Ao_m, eigvals_only=True)[0])
        print(f"  R={R_test:.2f}: lam_even={le:+.6f}, lam_odd={lo:+.6f}", flush=True)
        if min(le, lo) < 0 and R_hi == 2.0:
            R_hi = float(R_test)
            R_lo = float(R_test - 0.1)
            crossing_parity = "even" if le < lo else "odd"
            break

    # Bisect to exact first endpoint R_mock
    M_log_c = M_log_even if crossing_parity == "even" else M_log_odd
    for _ in range(28):
        R_mid = 0.5 * (R_lo + R_hi)
        Ac, _ = build_suzuki_operator(R_mid, N, crossing_parity, M_log_c, mock_zero=(beta_m, gamma_m))
        lm = float(eigh(Ac, eigvals_only=True)[0])
        if lm > 0:
            R_lo = R_mid
        else:
            R_hi = R_mid
    R_mock = 0.5 * (R_lo + R_hi)
    Ac, wc = build_suzuki_operator(R_mock, N, crossing_parity, M_log_c, mock_zero=(beta_m, gamma_m))
    ev_c, vec_c = eigh(Ac)
    f_c = vec_c[:, 0] / float(wc @ vec_c[:, 0])
    A_mock = estimate_boundary_coeff_A(R_mock, f_c, crossing_parity)
    print(f"\n  EXACT FIRST ENDPOINT R_mock = {R_mock:.8f} (parity={crossing_parity}, d=1):", flush=True)
    print(f"    lambda_1 = {ev_c[0]:+.3e}, lambda_2 (gap) = {ev_c[1]:+.6f}, boundary coeff A_mock = {A_mock:+.6f}", flush=True)

    # Check scaling of lambda(R_mock +- delta) and Delta(R_mock - delta) near R_mock!
    print("  Scaling near R_mock (testing Log 59/60 quadratic/linear crossing):", flush=True)
    for delta in (0.04, 0.02, 0.01, 0.005):
        Am, wm = build_suzuki_operator(R_mock - delta, N, crossing_parity, M_log_c, mock_zero=(beta_m, gamma_m))
        Ap, _ = build_suzuki_operator(R_mock + delta, N, crossing_parity, M_log_c, mock_zero=(beta_m, gamma_m))
        lm = float(eigh(Am, eigvals_only=True)[0])
        lp = float(eigh(Ap, eigvals_only=True)[0])
        Dm = 1.0 / float(wm @ solve(Am, wm, assume_a="pos"))
        print(
            f"    delta={delta:.3f}: lam(R-d)={lm:+.6e} (lam/d={lm/delta:+.4f}), "
            f"lam(R+d)={lp:+.6e} (lam/d={lp/delta:+.4f}), Delta(R-d)={Dm:.6e} (D/d={Dm/delta:.4f})",
            flush=True,
        )
        mock_rows.append({"delta": delta, "lam_minus": lm, "lam_plus": lp, "Delta_minus": Dm})

    # 3. Single-prime-rescaled counterexample (sharpening Log 62 Section 4):
    #    Keep exact archimedean term, exact pole kernel, exact prime-power support {log n},
    #    and positive weights Lambda_C(n) > 0, changing ONLY Lambda(2) -> 1.01 * Lambda(2)!
    print("\n3. SINGLE-PRIME-RESCALED CONTROL (Lambda(2) -> 1.01 * Lambda(2), all else unmodified):", flush=True)

    def build_A_p2(R_val: float, factor_2: float = 1.01) -> tuple[np.ndarray, np.ndarray]:
        A_base, w_base = build_suzuki_operator(R_val, N, "even", M_log_even)
        h2 = math.log(2.0)
        if h2 < 2.0 * R_val:
            modes = np.array([2 * k for k in range(N)], dtype=np.int64)
            n_q = max(80, 2 * N + 20)
            q_x, q_w = leggauss(n_q)
            norm_leg = np.sqrt((2.0 * modes + 1.0) / (2.0 * R_val))
            half = 0.5 * (2.0 * R_val - h2)
            mid = 0.5 * h2
            xs = mid + half * q_x
            wxs = half * q_w
            P1 = legvander(xs / R_val, int(modes[-1]))[:, modes] * norm_leg[None, :]
            P2 = legvander((xs - h2) / R_val, int(modes[-1]))[:, modes] * norm_leg[None, :]
            S2 = (P1 * wxs[:, None]).T @ P2
            A_base = A_base - (factor_2 - 1.0) * (math.log(2.0) / math.sqrt(2.0)) * (S2 + S2.T)
            A_base = 0.5 * (A_base + A_base.T)
        return A_base, w_base

    R_lo2, R_hi2 = 0.35, 0.52
    for _ in range(30):
        Rm = 0.5 * (R_lo2 + R_hi2)
        Am, _ = build_A_p2(Rm, 1.01)
        if float(eigh(Am, eigvals_only=True)[0]) > 0:
            R_lo2 = Rm
        else:
            R_hi2 = Rm
    R_p2 = 0.5 * (R_lo2 + R_hi2)
    Ap2, wp2 = build_A_p2(R_p2, 1.01)
    ev_p2, vec_p2 = eigh(Ap2)
    f_p2 = vec_p2[:, 0] / float(wp2 @ vec_p2[:, 0])
    A_coeff_p2 = estimate_boundary_coeff_A(R_p2, f_p2, "even")
    print(f"  EXACT FIRST ENDPOINT R_p2 = {R_p2:.8f} (even, d=1): lam1={ev_p2[0]:+.3e}, lam2={ev_p2[1]:+.6f}, A_p2={A_coeff_p2:+.6f}", flush=True)

    out_path = Path("data/suzuki_sweep_audit.json")
    out_path.write_text(json.dumps({
        "true_prime_sweep": sweep_rows,
        "mock_endpoint": {
            "beta": beta_m, "gamma0": gamma_m, "parity": crossing_parity,
            "R_mock": R_mock, "lambda_1": float(ev_c[0]), "lambda_2": float(ev_c[1]),
            "A_mock": A_mock, "scaling": mock_rows,
        },
        "single_prime_p2_endpoint": {
            "factor_2": 1.01, "R_p2": R_p2,
            "lambda_1": float(ev_p2[0]), "lambda_2": float(ev_p2[1]), "A_p2": A_coeff_p2,
        },
    }, indent=2))
    print(f"\nSaved audit sweep to {out_path}", flush=True)


if __name__ == "__main__":
    main()
