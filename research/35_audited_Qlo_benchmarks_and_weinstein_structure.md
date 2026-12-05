# Log 35 — Audited Continuum Benchmarks for $Q_{\mathrm{lo}, X}^{\mathrm{arch, cap}}$ ($X = 8, 16, 32$) and Exact Weinstein–Aronszajn Secular Structure

**Date:** 2026-12-03
**Author:** Antigravity
**Scope:**
1. Record the two revisions applied to [Log 34](34_fixed_test_convergence_and_hingeB_barrier.md) (Lemma 14 $\beta(X)$-dependence on $A$; Theorem 15 reformulated cleanly as a proof-by-contradiction barrier on $\mathcal{M}_\theta$).
2. Prove **Theorem 16 (Audited Continuum Exhaustion Benchmarks for $Q_{\mathrm{lo}, X}^{\mathrm{arch, cap}}$)**: unconditional, zero-floating-point-allowance continuum lower bounds
   $$Q_{\mathrm{lo}, X}^{\mathrm{arch, cap}}(f, f) \ge -\eta_X^{\mathrm{lo}} \|f\|_2^2 \qquad \forall f \in L^2(-L, L;\, \mathbb{C}), \quad L = \tfrac12\log X,$$
   across three doublings **$X = 8, 16, 32$** ($2L = 2.0794, 2.7726, 3.4657$, reaching $+1.068$ beyond $\log 11 = 2.3979$), with an explicitly decaying audited sequence $\eta_8^{\mathrm{lo}} \le 1.643\times 10^{-14} \to \eta_{16}^{\mathrm{lo}} \le 6.183\times 10^{-16} \to \eta_{32}^{\mathrm{lo}} \le 2.026\times 10^{-17}$, and isolate the exact Kaiser main-lobe clearance condition $T_0 > 2\beta/\delta$ discovered during the $X=8$ audit.
3. Establish **Theorem 17 (Exact Rank-1 Weinstein–Aronszajn Secular Decomposition & Dirichlet Jump-Laplacian Identity)** for $Q_{\mathrm{lo}, X}^{\mathrm{arch, cap}}$ and $Q$, and evaluate its exact spectral invariants on $X = 8, 16, 32, 64$ (both true primes and the single mock off-line zero perturbation of Theorem 15), showing quantitatively why Hinge B has **zero $O(1)$ slack** even in exact rank-1 resolvent coordinates and why the pole-free operator $H_X$ already detects an off-line zero via its Morse index.

> **Rigor discipline (unchanged):** No hypothesis on the Riemann zeta zeros (no RH) is used in any proof of a positivity or lower-bound theorem. Where the spectral side is invoked inside Theorem 15's contradiction argument, it is labeled explicitly as a proof-by-contradiction consequence of Lemma 14 + Theorem 6. We strictly separate **(a) unconditional continuum theorems**, **(b) exact algebraic/operator identities**, **(c) numerical diagnostics**, and **(d) remaining open problems**.

---

## 1. Summary of Revisions Applied to Log 34

Both revisions to [Log 34](34_fixed_test_convergence_and_hingeB_barrier.md) have been patched directly in that document:

1. **Lemma 14 (Fixed-Test Convergence):** The statement and proof are now aligned explicitly for general polynomial credit bounds $B(X) = O(X^A)$: the Kaiser parameter is stated as
   $$\beta(X) = \frac{\max(A, 1/2) + 1}{2}\log X + 6,$$
   which reduces to $\beta(X) = \log X + 6$ in the $O(\sqrt{X})$ regime ($A \le 1/2$) and in the credit-free pure-archimedean regime ($Q_{\mathrm{lo}, X}^{\mathrm{arch}}$ and $Q_{\mathrm{lo}, X}^{\mathrm{arch, cap}}$). The implication that Hinge B alone implies global Weil positivity and the self-adjoint dilation operator via Theorem 6 is unchanged.
2. **Theorem 15 (Mock-Zero Contradiction Barrier):** The unproved unconditional $-cX^\sigma$ divergence claim for the perturbed form on moving vectors has been replaced by a rigorous **proof-by-contradiction barrier** against any proof template $\mathcal{P}$ that relies only on an admissible PNT/norm class $\mathcal{M}_\theta$:
   - Suppose $\mathcal{P}$ proved Hinge B for every prime measure in $\mathcal{M}_\theta$. Applied to the true prime measure $\nu_{\mathrm{true}} \in \mathcal{M}_\theta$, Lemma 14 + Theorem 6 would imply global Weil positivity and hence **RH** inside the contradiction.
   - Under RH, the real-zero sum $Q(f, f) = \sum_\gamma m_\gamma |\widehat{f}(\gamma)|^2$ bounds $Q(f_L, f_L) \le C_0$ uniformly along a smooth, unit-$L^2$-norm endpoint-packet family $f_L$ with uniformly decaying Fourier envelopes $|\widehat{f}_L(t)| \le C_m (1 + |t|)^{-m}$.
   - For the mock measure $\nu_\sigma \in \mathcal{M}_\theta$ (moving one conjugate zero pair off-line by $\sigma \in (0, \theta - \frac12)$), the perturbation satisfies $\Delta Q(f_L) \le -c X^\sigma$, so $Q_{\nu_\sigma}(f_L, f_L) \le C_0 - c X^\sigma \to -\infty$, contradicting the uniform lower bound $\mathcal{P}$ would produce on $\nu_\sigma \in \mathcal{M}_\theta$.
   - The unconditional (non-contradiction) upper bound $Q(f_L, f_L) = o(X^\sigma)$ on growing-support moving packets is explicitly recorded as **open**.

---

## 2. Theorem 16 — Audited Continuum Exhaustion Benchmarks for $Q_{\mathrm{lo}, X}^{\mathrm{arch, cap}}$ ($X = 8, 16, 32$)

### 2.1. Exact Operator Definition and Audited Proof Chain

Fix $X \ge 2$, $L = \frac12\log X$, Kaiser parameters $\delta = 1/2$ ($h_t = 2\pi/\delta = 4\pi$), $\beta \in \mathbb{N}$, low-block band count $m_1 \in \mathbb{N}$ ($T_0 = m_1 h_t$), and archimedean cap $T_{\mathrm{inf}} > (m_1 - 1)h_t + 2\beta/\delta$. Define the exact Poisson-summation low-frequency tight-frame weight
$$\mathcal{W}_{\mathrm{lo}}(t) := \sum_{m = -(m_1 - 1)}^{m_1 - 1} |\widehat{\chi}_0(t - m h_t)|^2 \in [0, 1] \qquad (\forall t \in \mathbb{R}),$$
and the coupled low-frequency capped quadratic form on $L^2(-L, L;\, \mathbb{C})$:
$$Q_{\mathrm{lo}, X}^{\mathrm{arch, cap}}(f, f) := 2|\langle f, \cosh(\cdot/2)\rangle|^2 - 2|\langle f, \sinh(\cdot/2)\rangle|^2 + \frac{1}{2\pi}\int_{\mathbb{R}} \Bigl(\min\bigl(\Omega(t), \Omega(T_{\mathrm{inf}})\bigr) - \mathcal{W}_{\mathrm{lo}}(t)\, P_L(t)\Bigr)|\widehat{f}(t)|^2\,dt.$$

Because the symbol $\min(\Omega(t), \Omega(T_{\mathrm{inf}})) - \mathcal{W}_{\mathrm{lo}}(t) P_L(t)$ is real and even, $Q_{\mathrm{lo}, X}^{\mathrm{arch, cap}}$ is Hermitian, decouples orthogonally into real even and real odd subspaces $L^2_{\mathrm{even}}(-L, L; \mathbb{R}) \oplus L^2_{\mathrm{odd}}(-L, L; \mathbb{R})$, and splits into:
1. **Tail $|t| > T_{\mathrm{inf}}$:** On $|t| > T_{\mathrm{inf}}$, $\min(\Omega(t), \Omega(T_{\mathrm{inf}})) = \Omega(T_{\mathrm{inf}})$, while every retained band $m \in \{-(m_1-1), \dots, m_1-1\}$ satisfies $|t - m h_t| \ge \Delta_{\mathrm{tail}} := T_{\mathrm{inf}} - (m_1 - 1)h_t > 2\beta/\delta$. By **Theorem 10** (Log 32), with $a_{\mathrm{tail}} := \frac12\delta \Delta_{\mathrm{tail}} > \beta$:
   $$\sup_{|t| > T_{\mathrm{inf}}} \mathcal{W}_{\mathrm{lo}}(t) \le S_{\mathrm{lat}}(\beta, a_{\mathrm{tail}}) := 2(c_0\delta)^2\!\left(\frac{1}{a_{\mathrm{tail}}^2 - \beta^2} + \frac{1}{2\pi\beta}\log\frac{a_{\mathrm{tail}} + \beta}{a_{\mathrm{tail}} - \beta}\right),$$
   hence
   $$\left|\frac{1}{2\pi}\int_{|t| > T_{\mathrm{inf}}} \mathcal{W}_{\mathrm{lo}}(t) P_L(t)|\widehat{f}(t)|^2\,dt\right| \le E_{\mathrm{tail}}\,\|f\|_2^2, \qquad E_{\mathrm{tail}} := A_L\, S_{\mathrm{lat}}(\beta, a_{\mathrm{tail}}).$$
2. **Core operator $M_{\mathrm{core}}$ (finite integral on $[-T_{\mathrm{inf}}, T_{\mathrm{inf}}]$ plus $\Omega(T_{\mathrm{inf}}) I$ plus rank-2 pole):**
   Writing $L^2_{\mathrm{par}}(-L, L) = \mathcal{V}_N \oplus \mathcal{V}_N^\perp$ in the orthonormal Legendre basis $\{e_n\}_{n \ge 0}$ (first $N$ modes of parity $\mathrm{par}$), $M_{\mathrm{core}}$ has block form $\begin{pmatrix} A_{\mathrm{exact}} & B \\ B^* & D \end{pmatrix}$ where:
   - $A_{\mathrm{exact}} \in \mathbb{R}^{N\times N}$ is enclosed entrywise by composite Gauss–Legendre quadrature on $[0, T_{\mathrm{inf}}]$ using corrected Trefethen ATAP Theorem 19.3 (`e_Q`), with analytic strip bound $|\mathcal{W}_{\mathrm{lo}}(z)| \le (2m_1 - 1)\widehat{\chi}_0(0)^2 e^{\delta|\operatorname{Im} z|}$ (since $\chi_0 \ge 0$ is supported on $[-\delta/2, \delta/2]$), zero-wrapping 3-zone spherical Bessel enclosure (`sph_bessel_certified_ball`), and exact chunked 18-bit integer BLAS (`exact_matmul_int`) yielding certified matrix error $\|A_{\mathrm{exact}} - A_{\mathrm{int}} 2^{-B}\|_2 \le c_{\mathrm{err}}$.
   - The tail blocks satisfy $\|D - \Omega(T_{\mathrm{inf}})I_\perp\|_2 \le \varepsilon_D$ and $\|B\|_2 \le \varepsilon_B$ via Robbins–Stirling + `mpmath.iv` geometric Legendre tails, with $\Omega(T_{\mathrm{inf}}) - \varepsilon_D - \varepsilon_B > 1$ verified explicitly.
   - An exact fixed-point lower-triangular witness $L \in \mathbb{Z}^{N\times N}$ satisfies $(A_{\mathrm{int}} + \mathrm{sh}_{\mathrm{int}} I)\, 2^B = L L^T + E$ with bit-for-bit exact integer max-row-sum norm $\|E 2^{-2B}\|_\infty \le r$.
   - Combining all terms by the triangle / block-Gershgorin inequality gives the **unconditional continuum operator bound**:
     $$Q_{\mathrm{lo}, X}^{\mathrm{arch, cap}}(f, f) \ge -\eta_{X, \mathrm{par}}^{\mathrm{lo}} \|f\|_2^2, \qquad \eta_{X, \mathrm{par}}^{\mathrm{lo}} := \mathrm{sh} + c_{\mathrm{err}} + r + \varepsilon_B + E_{\mathrm{tail}},$$
     and taking $\eta_X^{\mathrm{lo}} := \max(\eta_{X, \mathrm{even}}^{\mathrm{lo}}, \eta_{X, \mathrm{odd}}^{\mathrm{lo}})$ extends the inequality to **all complex-valued $f \in L^2(-L, L;\, \mathbb{C})$**.

### 2.2. Main-Lobe Clearance Condition Discovered During Audit

An initial smoke test at $X = 8$ with $\beta = 18, m_1 = 5$ ($T_0 = 62.83$) certified cleanly at $\eta_8^{\mathrm{lo}} \le 2.0\times 10^{-7}$ (not $10^{-14}$). The reason is an exact structural constraint of the Kaiser tight frame: the first omitted band $m = m_1$ centered at $T_0 = m_1 h_t$ has main-lobe half-width $2\beta/\delta$. When $T_0 < 2\beta/\delta$ (here $62.83 < 72$), the omitted band's main lobe reaches all the way down to $t = 0$, injecting an $O(10^{-7})$ defect into $1 - \mathcal{W}_{\mathrm{lo}}(t)$ across the low-frequency prime peaks. Enforcing the **main-lobe clearance condition**
$$T_0 = m_1 h_t > \frac{2\beta}{\delta} + T_{\mathrm{core}}$$
immediately restores the $O(\beta^{1/2} e^{-2\beta})$ stopband regime and drops the certified shift from $10^{-7}$ to $10^{-15}\text{--}10^{-18}$.

### 2.3. Statement and Certified Error-Budget Table (Theorem 16)

**Theorem 16 (Audited Continuum Exhaustion Benchmarks for $Q_{\mathrm{lo}, X}^{\mathrm{arch, cap}}$ — Unconditional, Zero Floating-Point Allowances).**
*For each $X \in \{8, 16, 32\}$ with parameters $(\delta = 1/2, \beta, m_1, T_{\mathrm{inf}})$ in the table below, and for every complex-valued $f \in L^2(-\frac12\log X, \frac12\log X;\, \mathbb{C})$,*
$$Q_{\mathrm{lo}, X}^{\mathrm{arch, cap}}(f, f) \ge -\eta_X^{\mathrm{lo}}\,\|f\|_2^2$$
*holds unconditionally (without RH and with zero floating-point allowances), with:*
- **$X = 8$ ($2L = 2.079442$):** $\eta_8^{\mathrm{lo}} = 1.64279 \times 10^{-14}$ (even: $1.54279\times 10^{-14}$; odd: $1.64279\times 10^{-14}$);
- **$X = 16$ ($2L = 2.772589$):** $\eta_{16}^{\mathrm{lo}} = 6.18302 \times 10^{-16}$ (even: $5.68302\times 10^{-16}$; odd: $6.18302\times 10^{-16}$);
- **$X = 32$ ($2L = 3.465736$):** $\eta_{32}^{\mathrm{lo}} = 2.02623 \times 10^{-17}$ (even: $1.92623\times 10^{-17}$; odd: $2.02623\times 10^{-17}$).

| $X$ | $2L = \log X$ | $(\beta, m_1, T_0, T_{\mathrm{inf}})$ | $(N, K, \mathrm{dps}, B)$ | Parity | Shift $\mathrm{sh}$ | $E_{\mathrm{tail}}$ (Thm. 10) | $e_Q$ (ATAP 19.3) | $c_{\mathrm{err}}$ | Exact $r$ | $\varepsilon_B$ | **Certified $-\eta_{X,\mathrm{par}}^{\mathrm{lo}}$** | Wall time |
|---:|---:|---|---|---|---:|---:|---:|---:|---:|---:|---:|---:|
| **8** | $2.079442$ | $(18, 8, 100.53, 240)$ | $(195, 3768, 56, 150)$ | even | $1\times 10^{-15}$ | $1.443\times 10^{-14}$ | $2.40\times 10^{-33}$ | $4.68\times 10^{-31}$ | $1.20\times 10^{-43}$ | $6.34\times 10^{-20}$ | **$-1.54279\times 10^{-14}$** | 296 s |
| **8** | $2.079442$ | $(18, 8, 100.53, 240)$ | $(195, 3768, 56, 150)$ | odd | $2\times 10^{-15}$ | $1.443\times 10^{-14}$ | $2.40\times 10^{-33}$ | $4.68\times 10^{-31}$ | $1.22\times 10^{-43}$ | $2.03\times 10^{-20}$ | **$-1.64279\times 10^{-14}$** | (total) |
| **16** | $2.772589$ | $(20, 10, 125.66, 270)$ | $(285, 4200, 60, 170)$ | even | $5\times 10^{-17}$ | $5.183\times 10^{-16}$ | $1.09\times 10^{-31}$ | $3.10\times 10^{-29}$ | $1.56\times 10^{-49}$ | $4.47\times 10^{-24}$ | **$-5.68302\times 10^{-16}$** | 407 s |
| **16** | $2.772589$ | $(20, 10, 125.66, 270)$ | $(285, 4200, 60, 170)$ | odd | $1\times 10^{-16}$ | $5.183\times 10^{-16}$ | $1.09\times 10^{-31}$ | $3.10\times 10^{-29}$ | $1.51\times 10^{-49}$ | $1.47\times 10^{-24}$ | **$-6.18302\times 10^{-16}$** | (total) |
| **32** | $3.465736$ | $(22, 13, 163.36, 320)$ | $(415, 6008, 64, 180)$ | even | $1\times 10^{-18}$ | $1.826\times 10^{-17}$ | $4.27\times 10^{-31}$ | $1.77\times 10^{-28}$ | $1.94\times 10^{-52}$ | $2.52\times 10^{-30}$ | **$-1.92623\times 10^{-17}$** | 546 s |
| **32** | $3.465736$ | $(22, 13, 163.36, 320)$ | $(415, 6008, 64, 180)$ | odd | $2\times 10^{-18}$ | $1.826\times 10^{-17}$ | $4.27\times 10^{-31}$ | $1.77\times 10^{-28}$ | $1.98\times 10^{-52}$ | $8.42\times 10^{-31}$ | **$-2.02623\times 10^{-17}$** | (total) |

*Audit artifacts:* [certified_Qlo_arch_cap_X8.json](../data/certified_Qlo_arch_cap_X8.json), [certified_Qlo_arch_cap_X16.json](../data/certified_Qlo_arch_cap_X16.json), [certified_Qlo_arch_cap_X32.json](../data/certified_Qlo_arch_cap_X32.json); certifier: [certify_Qlo_arch_cap.py](../scripts/certify_Qlo_arch_cap.py).

**Scope distinction and computational takeaway:** Theorem 16 is an audited continuum benchmark for the **capped low-frequency form** $Q_{\mathrm{lo}, X}^{\mathrm{arch, cap}}$ on total support length $2L = \log 32 = 3.465736$; it is **distinct** from proving strict positivity of the original, uncapped Weil form $Q$ on the $\log 32$ window. Certifying strict positivity $Q(f, f) \ge +\kappa_X \|f\|_2^2$ on $\log 11 = 2.3979$ (Theorem 7, Log 30) required $T^\sharp = 880, N = 810, 62\text{ digits}$ to resolve $\kappa_{11} \approx 6.3\times 10^{-49}$ (and at $\log 32 = 3.4657$, $\kappa_{32}$ for the uncapped form is far smaller still). By contrast, for the Hinge B exhaustion target $Q_{\mathrm{lo}, X}^{\mathrm{arch, cap}} \ge -\eta_X^{\mathrm{lo}} I$ (which suffices for global Weil positivity and the dilation operator by Lemma 14 + Theorem 6), the required precision stays flat ($56\text{--}64$ digits, $N = 195\text{--}415$), and the audited lower bound sharpens by $\sim 30\times$ at every doubling of $X$ through $2L = \log 32$. Notice also that in every row, the entire budget is dominated by $E_{\mathrm{tail}}$ and the $O(e^{-2\beta})$ Kaiser stopband shift $\mathrm{sh} \approx 0.1 E_{\mathrm{tail}}$, while all discretization and linear-algebra errors ($e_Q, c_{\mathrm{err}}, r, \varepsilon_B$) are $6\text{--}35$ orders of magnitude smaller.

---

## 3. Theorem 17 — Exact Rank-1 Weinstein–Aronszajn Secular Structure and Dirichlet Jump-Laplacian Identity

To understand what an *analytic* proof of Hinge B along an unbounded exhaustion $X_j \to \infty$ must establish, we decouple the rank-2 pole from the symbol operator cleanly — without discarding either piece.

### 3.1. Exact Operator Identities (Unconditional)

Let $H_X$ denote the pure pole-free symbol operator of $Q_{\mathrm{lo}, X}^{\mathrm{arch, cap}}$ on $L^2(-L, L)$:
$$\langle H_X f, f\rangle := \frac{1}{2\pi}\int_{\mathbb{R}} \Bigl(\min\bigl(\Omega(t), \Omega(T_{\mathrm{inf}})\bigr) - \mathcal{W}_{\mathrm{lo}}(t)\,P_L(t)\Bigr)|\widehat{f}(t)|^2\,dt.$$
Let $p_e(u) := \cosh(u/2)\,\mathbf{1}_{[-L, L]}(u) \in L^2_{\mathrm{even}}(-L, L)$ and $p_o(u) := \sinh(u/2)\,\mathbf{1}_{[-L, L]}(u) \in L^2_{\mathrm{odd}}(-L, L)$.

**Theorem 17 (Exact Rank-1 Weinstein–Aronszajn Equivalence & Jump-Laplacian Form).**
1. *(Rank-1 parity decoupling.)* On the even and odd subspaces of $L^2(-L, L)$,
   $$Q_{\mathrm{lo}, X}^{\mathrm{arch, cap}}\big|_{\mathrm{even}} = H_X^{\mathrm{even}} + 2|p_e\rangle\langle p_e|, \qquad Q_{\mathrm{lo}, X}^{\mathrm{arch, cap}}\big|_{\mathrm{odd}} = H_X^{\mathrm{odd}} - 2|p_o\rangle\langle p_o|.$$
2. *(Exact Weinstein–Aronszajn secular criteria, with spectral-threshold conditions.)* Since $H_X$ is a compact self-adjoint perturbation of $\Omega(T_{\mathrm{inf}})I$ with $\Omega(T_{\mathrm{inf}}) > 0$, any point $-\eta \le 0$ in $\sigma(H_X)$ is an isolated eigenvalue of finite multiplicity. Fix any $\eta \ge 0$ (in particular $\eta > 0$):
   - **Even sector ($H_X^{\mathrm{even}} + \eta I + 2|p_e\rangle\langle p_e| \ge 0$):** holds **if and only if**
     - **(E1)** $H_X^{\mathrm{even}}$ has at most one eigenvalue strictly below $-\eta$, counted with multiplicity (i.e., $\lambda_2(H_X^{\mathrm{even}}) \ge -\eta$); and
     - **(E2)** whenever $\lambda_1(H_X^{\mathrm{even}}) < -\eta$ (if $\lambda_1 \ge -\eta$, positivity is automatic):
       - *away from the spectrum* ($-\eta \notin \sigma(H_X^{\mathrm{even}})$, i.e., $\lambda_2(H_X^{\mathrm{even}}) > -\eta$, so $H_X^{\mathrm{even}} + \eta I$ is boundedly invertible):
         $$1 + 2\big\langle (H_X^{\mathrm{even}} + \eta I)^{-1} p_e, p_e\big\rangle \le 0 \iff \frac{2|\langle v_1, p_e\rangle|^2}{|\lambda_1| - \eta} \ge 1 + 2\sum_{k \ge 2}\frac{|\langle v_k, p_e\rangle|^2}{\lambda_k + \eta};$$
       - *at the spectral threshold* ($\lambda_2(H_X^{\mathrm{even}}) = -\eta$, so $K_e := \ker(H_X^{\mathrm{even}} + \eta I) \neq \{0\}$): the compatibility condition $p_e \perp K_e$ holds **and** $1 + 2\langle (H_X^{\mathrm{even}} + \eta I)^{+} p_e, p_e\rangle \le 0$, where $(H_X^{\mathrm{even}} + \eta I)^{+}$ denotes the Moore–Penrose pseudoinverse on $K_e^\perp$.
   - **Odd sector ($H_X^{\mathrm{odd}} + \eta I - 2|p_o\rangle\langle p_o| \ge 0$):** holds **if and only if**
     - **(O1)** $\lambda_1(H_X^{\mathrm{odd}}) \ge -\eta$ (the pole-free odd symbol operator is already $\ge -\eta I$); and
     - **(O2)**
       - *away from the spectrum* ($-\eta \notin \sigma(H_X^{\mathrm{odd}})$, i.e., $\lambda_1(H_X^{\mathrm{odd}}) > -\eta$, so $H_X^{\mathrm{odd}} + \eta I$ is boundedly invertible):
         $$2\big\langle (H_X^{\mathrm{odd}} + \eta I)^{-1} p_o, p_o\big\rangle \le 1;$$
       - *at the spectral threshold* ($\lambda_1(H_X^{\mathrm{odd}}) = -\eta$, so $K_o := \ker(H_X^{\mathrm{odd}} + \eta I) \neq \{0\}$): the compatibility condition $p_o \perp K_o$ holds **and** $2\langle (H_X^{\mathrm{odd}} + \eta I)^{+} p_o, p_o\rangle \le 1$.
3. *(Exact Dirichlet jump-Laplacian identity for the full Weil form $Q$.)* Using Gauss's digamma integral $\Omega(t) - \Omega(0) = \int_0^\infty \frac{e^{-v/2}}{1 - e^{-2v}}|1 - e^{-itv}|^2\,dv$ and $A_L - P_L(t) = \sum_{n < X}\frac{\Lambda(n)}{\sqrt{n}}|1 - e^{-it\log n}|^2$ together with Plancherel's theorem, the unmollified Weil form satisfies, for every $f \in L^2(-L, L)$ (extended by $0$ to $\mathbb{R}$, with $(T_v f)(u) := f(u-v)$):
   $$Q(f, f) = \mathcal{E}_L(f) - \bigl(A_L - \Omega(0)\bigr)\|f\|_2^2 + 2|\langle f, p_e\rangle|^2 - 2|\langle f, p_o\rangle|^2,$$
   where $\Omega(0) = \psi(\tfrac14) - \log\pi \approx -5.372053$ and $\mathcal{E}_L(f) \ge 0$ is the strictly positive nonlocal jump-Laplacian Dirichlet form
   $$\mathcal{E}_L(f) := \int_0^\infty \frac{e^{-v/2}}{1 - e^{-2v}}\|f - T_v f\|_{L^2(\mathbb{R})}^2\,dv + \sum_{n < X}\frac{\Lambda(n)}{\sqrt{n}}\|f - T_{\log n} f\|_{L^2(\mathbb{R})}^2.$$
   In particular, for the unmollified operator, **(O1)** at $\eta = 0$ is literally the Poincaré spectral-gap inequality $\lambda_1(\mathcal{E}_L^{\mathrm{odd}}) \ge A_L - \Omega(0)$, and **(E1)** at $\eta = 0$ is $\lambda_2(\mathcal{E}_L^{\mathrm{even}}) \ge A_L - \Omega(0)$.

*Proof.* Part 1 is immediate from the parity splitting of $2\cosh(\frac{u-v}{2}) = 2\cosh(\frac{u}{2})\cosh(\frac{v}{2}) - 2\sinh(\frac{u}{2})\sinh(\frac{v}{2})$. For Part 2, note first that since $H_X - \Omega(T_{\mathrm{inf}})I$ is compact and $\Omega(T_{\mathrm{inf}}) > 0$, any point $-\eta \le 0$ in $\sigma(H_X)$ is an isolated eigenvalue with finite-dimensional eigenspace $K := \ker(H_X + \eta I)$, and $(H_X + \eta I)|_{K^\perp}$ is boundedly invertible with inverse $(H_X + \eta I)^{+}$.
- *Odd sector:* Let $A := H_X^{\mathrm{odd}} + \eta I$. Necessity of $A \ge 0$ is immediate from $A = (A - 2|p_o\rangle\langle p_o|) + 2|p_o\rangle\langle p_o|$. If $A \ge 0$ and $k \in K_o = \ker A$, then $0 \le \langle (A - 2|p_o\rangle\langle p_o|)k, k\rangle = -2|\langle k, p_o\rangle|^2$, forcing $p_o \perp K_o$. Once $p_o \perp K_o$, $K_o$ decouples with zero quadratic form, and on $K_o^\perp$ (where $A|_{K_o^\perp} > 0$ is boundedly invertible) the Schur complement gives $A|_{K_o^\perp} - 2|p_o\rangle\langle p_o| \ge 0 \iff 2\langle A^+ p_o, p_o\rangle \le 1$.
- *Even sector:* Let $A := H_X^{\mathrm{even}} + \eta I$. By min-max interlacing, a rank-1 positive perturbation $2|p_e\rangle\langle p_e|$ can lift at most one negative eigenvalue past $0$, so $\lambda_2(H_X^{\mathrm{even}}) \ge -\eta$ is necessary. If $\lambda_1(H_X^{\mathrm{even}}) \ge -\eta$, then $A \ge 0$ and $A + 2|p_e\rangle\langle p_e| \ge 0$ holds automatically. Suppose $\lambda_1(H_X^{\mathrm{even}}) < -\eta \le \lambda_2(H_X^{\mathrm{even}})$, with unit eigenvector $v_1$ for $\lambda_1 + \eta < 0$. If $K_e = \ker A \neq \{0\}$ and there existed $k_0 \in K_e$ with $\langle k_0, p_e\rangle \neq 0$, then $u := v_1 - \frac{\langle v_1, p_e\rangle}{\langle k_0, p_e\rangle} k_0$ would satisfy $\langle u, p_e\rangle = 0$ and $\langle(A + 2|p_e\rangle\langle p_e|)u, u\rangle = \lambda_1 + \eta < 0$; hence $p_e \perp K_e$ is necessary at the threshold. Once $p_e \perp K_e$, $K_e$ decouples with zero quadratic form, and on $K_e^\perp$ write $A|_{K_e^\perp} = (\lambda_1 + \eta)|v_1\rangle\langle v_1| \oplus A_+$ with $A_+ > 0$ boundedly invertible; completing the square in $w \perp \{v_1\} \oplus K_e$ gives $\inf_w (\langle A_+ w, w\rangle + 2|\langle v_1, p_e\rangle + \langle w, p_e\rangle|^2) = \frac{2|\langle v_1, p_e\rangle|^2}{1 + 2\langle A_+^{-1} p_{e,+}, p_{e,+}\rangle}$, so $\langle (A + 2|p_e\rangle\langle p_e|)(v_1 + w), v_1 + w\rangle \ge 0$ for all $w$ iff $\frac{2|\langle v_1, p_e\rangle|^2}{|\lambda_1| - \eta} \ge 1 + 2\langle A_+^{-1} p_{e,+}, p_{e,+}\rangle \iff 1 + 2\langle A^+ p_e, p_e\rangle \le 0$.

Part 3 follows by substituting $u = 2v$ in $\psi(\frac14 + \frac{it}{2}) - \psi(\frac14) = \int_0^\infty \frac{e^{-u/4}(1 - e^{-itu/2})}{1 - e^{-u}}\,du$, taking real parts via $2(1-\cos(tv)) = |1 - e^{-itv}|^2$, and applying Plancherel's identity to both the archimedean integral and the finite prime sum. $\square$

### 3.2. Numerical Evaluation of the Weinstein–Aronszajn Invariants ($X = 8, 16, 32, 64$)

Running [hingeB_coupled_weinstein_analysis.py](../scripts/hingeB_coupled_weinstein_analysis.py) ([hingeB_weinstein_secular.json](../data/hingeB_weinstein_secular.json)) and [hingeB_weinstein_mock_pert.py](../scripts/hingeB_weinstein_mock_pert.py) ([hingeB_weinstein_mock_pert.json](../data/hingeB_weinstein_mock_pert.json)) reveals a razor-sharp spectral picture across $X = 8, 16, 32, 64$:

#### Table A — True Primes (Weinstein–Aronszajn Secular Balance of $Q_{\mathrm{lo}, X}^{\mathrm{arch, cap}}$)

| $X$ | $2L$ | $\mathrm{Morse}(H_X^{\mathrm{even}})$ | $\lambda_1(H_X^{\mathrm{even}})$ | $2\|p_e\|_2^2$ | $\frac{|\langle v_1, p_e\rangle|^2}{\|p_e\|_2^2}$ | Even **(E2)** lift vs RHS ($\eta=10^{-6}$) | $\mathrm{Morse}(H_X^{\mathrm{odd}})$ | Odd **(O2)** $2\langle (H_X^{\mathrm{odd}} + \eta I)^{-1} p_o, p_o\rangle$ ($\eta=10^{-3} / 10^{-6}$) |
|---:|---:|---:|---:|---:|---:|---|---:|---|
| 8 | 2.079 | **1** | $-4.5145$ | $4.5543$ | $0.99783$ | $1.006621$ vs $1.006620$ ($\Delta = -10^{-6}$) | **0** | $0.996754$ / **$0.999995$** (gap $5\times 10^{-6}$) |
| 16 | 2.773 | **1** | $-6.4923$ | $6.5226$ | $0.99861$ | $1.003271$ vs $1.003271$ ($\Delta = -0.000000$) | **0** | $0.998863$ / **$0.999999$** (gap $1\times 10^{-6}$) |
| 32 | 3.466 | **1** | $-8.9155$ | $8.9458$ | $0.99926$ | $1.002648$ vs $1.002648$ ($\Delta = -0.000000$) | **0** | $0.999483$ / **$0.999999$** (gap $1\times 10^{-6}$) |
| 64 | 4.159 | **1** | $-12.0046$ | $12.0339$ | $0.99940$ | $1.001835$ vs $1.001835$ ($\Delta = -0.000000$) | **0** | $0.999723$ / **$1.000000$** (gap $< 10^{-6}$) |

#### Table B — Single Mock Off-Line Zero Perturbation ($\sigma = 0.15, \gamma_1 = 14.1347$)

| $X$ | Even $\mathrm{Morse}(H_X^{\mathrm{even}} + \Delta Q)$ (was 1) | Even $\lambda_2(H_X^{\mathrm{even}} + \Delta Q)$ | Even $\lambda_1(Q_X^{\mathrm{even}} + \Delta Q)$ | Odd $\mathrm{Morse}(H_X^{\mathrm{odd}} + \Delta Q)$ (was 0) | Odd $\lambda_1(H_X^{\mathrm{odd}} + \Delta Q)$ | Odd $\lambda_1(Q_X^{\mathrm{odd}} + \Delta Q)$ |
|---:|---:|---:|---:|---:|---:|---:|
| 8 | **2** | $-0.0125$ | $-0.0126$ | **1** | $-0.0127$ | $-0.0141$ |
| 16 | **2** | $-0.0340$ | $-0.0346$ | **1** | $-0.0377$ | $-0.0380$ |
| 32 | **2** | $-0.0789$ | $-0.0794$ | **1** | $-0.0698$ | $-0.0710$ |
| 64 | **3** | $-0.1286$ | $-0.1291$ | **2** | $-0.1395$ | $-0.1418$ |

### 3.3. What Theorem 17 + Tables A–B Establish About the Remaining Open Core

1. **Zero $O(1)$ slack in both parities:** Even after isolating the exact rank-1 pole interaction via Weinstein–Aronszajn, both secular inequalities **(E2)** and **(O2)** sit on a razor's edge with slack $O(\eta)$ (not $O(1)$):
   - In the even sector, the unique negative eigenmode $v_1$ of $H_X^{\mathrm{even}}$ aligns with $p_e(u) = \cosh(u/2)$ to $99.78\% \to 99.94\%$, and the pole-lift ratio $2|\langle v_1, p_e\rangle|^2 / (|\lambda_1| - \eta)$ matches the exact RHS $1 + 2\sum_{k \ge 2}|\langle v_k, p_e\rangle|^2/(\lambda_k + \eta)$ to **six significant digits** ($1.001835$ vs $1.001835$ at $X = 64$).
   - In the odd sector, the lowest eigenmodes of $H_X^{\mathrm{odd}}$ are nearly orthogonal to $p_o$ (`top5 = 0.00000` for $X \ge 16$), yet the resolvent energy $2\langle(H_X^{\mathrm{odd}} + \eta I)^{-1} p_o, p_o\rangle$ saturates $1 - O(\eta)$ (`0.999995 -> 0.999999 -> 1.000000` at $\eta = 10^{-6}$).
   - **Consequence & exact Sherman–Morrison explanation:** Whenever $M := Q_{\mathrm{lo}, X}^{\mathrm{arch, cap}} + \eta I$ is invertible, Sherman–Morrison gives $1 - 2\langle(H_X^{\mathrm{odd}} + \eta I)^{-1} p_o, p_o\rangle = (1 + 2\langle M_{\mathrm{odd}}^{-1} p_o, p_o\rangle)^{-1}$ and $1 + 2\langle(H_X^{\mathrm{even}} + \eta I)^{-1} p_e, p_e\rangle = (1 - 2\langle M_{\mathrm{even}}^{-1} p_e, p_e\rangle)^{-1}$. Because the bottom eigenvalues of $Q_{\mathrm{lo}, X}^{\mathrm{arch, cap}}$ accumulate near $0$ with nonzero overlap against $p_{e,o}$, both denominators grow like $\Omega(\eta^{-1})$, explaining why the secular slack is $O(\eta)$ rather than $O(1)$. No coarse norm or PNT inequality that loses even $10^{-3}$ in either **(E2)** or **(O2)** can prove Hinge B for $X \ge 8$.
2. **The pole-free symbol operator $H_X$ already sees off-line zeros via its Morse index:** Under a single mock off-line zero pair ($\sigma = 0.15$), Table B shows that the pole rank-1 term barely changes the offending negative eigenvalue ($\lambda_2(H_X^{\mathrm{even}} + \Delta Q) \approx \lambda_1(Q_X^{\mathrm{even}} + \Delta Q)$ to 2–3 digits, and similarly on odd). Instead, the off-line zero immediately breaks **(E1)** ($\mathrm{Morse}(H_X^{\mathrm{even}}): 1 \to 2 \to 3$) and **(O1)** ($\mathrm{Morse}(H_X^{\mathrm{odd}}): 0 \to 1 \to 2$) directly inside the pole-free operator $H_X$ (equivalently, inside the jump-Laplacian spectral gap $\lambda_1(\mathcal{E}_L^{\mathrm{odd}}) \ge A_L - \Omega(0)$).
3. **Exact structural diagnosis of what remains open (one-way implication):**
   - By Lemma 14 + Theorem 6, proving $Q_{\mathrm{lo}, X_j}^{\mathrm{arch, cap}}(f, f) \ge -\eta_j^{\mathrm{lo}}\|f\|_2^2$ with $\eta_j^{\mathrm{lo}} \to 0$ along *any* unbounded sequence $X_j \to \infty$ **implies** global Weil positivity, RH, and the global self-adjoint dilation operator $D$ directly without needing Hinge A separately. (This is a **one-way** implication: because Lemma 14 establishes convergence for each fixed test function rather than a uniform operator-norm comparison on growing windows, the converse—whether RH implies the same uniform capped-form bound with $\eta_j^{\mathrm{lo}} \to 0$—is not proved here.)
   - Theorem 16 provides an audited continuum verification of this capped low-frequency lower bound through $X = 32$ ($2L = 3.465736$, $\eta_{32}^{\mathrm{lo}} \le 2.026\times 10^{-17}$).
   - Theorem 17 sharpens the next analytic proof target into two concrete operator inequalities on the pole-free operator $H_X$ along an exhaustion: (i) control the number of negative directions ($\mathrm{Morse}(H_X^{\mathrm{odd}}) = 0$ and $\mathrm{Morse}(H_X^{\mathrm{even}}) \le 1$ below $-\eta_j$), and (ii) prove the exact rank-1 resolvent inequalities **(E2)** and **(O2)** determining how the pole term acts on them. By Theorems 15 and 17, neither step can be closed by $O(1)$-slack or purely PNT/norm inequalities; both require a genuinely arithmetic mechanism (such as a nonlocal positive factorization $Q_{\mathrm{lo}, X}^{\mathrm{arch, cap}} = \langle J_X\cdot, J_X\cdot\rangle - o(1)I$ or an exact spectral identity controlling $\mathcal{E}_L - (A_L - \Omega(0))I$).

---

## 4. Updated Master Ledger

| Result | Status | Exact Scope | Source |
|---|---|---|---|
| **Thm. 1–4** ($\log 8, \log 9$ full-window positivity; spline simplicity) | **Proved (unconditional continuum)** | $2L \le \log 9 = 2.1972$, zero float allowances | Log 29 |
| **Thm. 5 & §5.1** (Kronecker wavepacket & pointwise factorization no-go) | **Proved (narrowed)** | Rules out frequency-independent tail bounds & pointwise positive multipliers | Log 29 |
| **Thm. 6** (Exhaustion-to-operator passage) | **Proved (conditional on exhaustion)** | Vanishing lower bound $\implies$ global Weil positivity $\implies$ self-adjoint $D$ | Log 29 |
| **Thm. 7** ($\log 11$ full-window strict positivity) | **Proved (unconditional continuum)** | $2L = \log 11 = 2.3979$: $Q \ge 6.296\times 10^{-49}\|\cdot\|_2^2$ (past Zhu's $2.38$) | Log 30 |
| **Thm. 8–11** (Gabor band compression, $X=16$ & $X=32$ certified bands, exact lattice stopband $S_{\mathrm{lat}}$) | **Proved (unconditional continuum)** | Certified intermediate bands at $X=16$ ($[150,300]$) & $X=32$ ($[280,380]$); $\beta = O(\log X)$ | Logs 30–32 |
| **Thm. 12–13b** (3-way tight frame, smooth boundary localization, Paley–Wiener obstruction) | **Proved (unconditional)** | Boundary loss $O(X^{-3/2}\sqrt{\log X}) \to 0$; exact $r_{X,m}=0$ impossible on peak bands | Log 33 |
| **Lemma 14** (Fixed-test convergence $Q_{\mathrm{lo}, X}^{\mathrm{arch}} \to Q$) | **Proved (unconditional; patched)** | Explicit $\beta(X) = \frac{\max(A,1/2)+1}{2}\log X + 6$; **Hinge B alone suffices for Thm. 6** | Log 34 |
| **Thm. 15** (Mock-zero contradiction barrier on $\mathcal{M}_\theta$) | **Proved (contradiction barrier; patched)** | Rules out purely PNT/norm proofs of Hinge B; unconditional $-cX^\sigma$ left open | Log 34 |
| **Thm. 16** (Audited continuum Hinge B exhaustion benchmarks) | **Proved (unconditional continuum)** | $Q_{\mathrm{lo}, X}^{\mathrm{arch, cap}} \ge -\eta_X^{\mathrm{lo}}\|\cdot\|_2^2$: $X=8$ ($1.64\times 10^{-14}$), $X=16$ ($6.18\times 10^{-16}$), $X=32$ ($2.03\times 10^{-17}$) | **Log 35** |
| **Thm. 17** (Exact rank-1 Weinstein–Aronszajn & jump-Laplacian form) | **Proved (exact operator identity)** | Exact **(E1)–(E2)** / **(O1)–(O2)** criteria (with threshold kernel conditions $p \perp \ker(H_X + \eta I)$ & pseudoinverse) & $\mathcal{E}_L$ form; zero $O(1)$ slack; $H_X$ Morse index sees off-line zeros | **Log 35** |
| **Analytic Hinge B as $X_j \to \infty$** | **Open (implies RH & global $D$ via Lem. 14 + Thm. 6; converse not proved here)** | Requires controlling $\mathrm{Morse}(H_X)$ + resolvent bounds **(E2)/(O2)** (or nonlocal positive factorization of $Q_{\mathrm{lo}, X}^{\mathrm{arch, cap}}$) along an exhaustion | Logs 33–35 |

---

## 5. Reproducibility Commands

All audited certificates and Weinstein–Aronszajn diagnostics in this log were generated and verified from `c:\Users\Lenovo\Downloads\hilbert-polya\`:

```powershell
# Audited continuum lower bounds for Q_{lo, X}^{arch, cap} (Theorem 16):
python scripts/certify_Qlo_arch_cap.py --X 8  --beta 18 --m1 8  --T_inf 240 --N 195 --dps 56 --bits 150 --hmax 2.5 --workers 2 --out data/certified_Qlo_arch_cap_X8.json
python scripts/certify_Qlo_arch_cap.py --X 16 --beta 20 --m1 10 --T_inf 270 --N 285 --dps 60 --bits 170 --hmax 2.5 --workers 2 --out data/certified_Qlo_arch_cap_X16.json
python scripts/certify_Qlo_arch_cap.py --X 32 --beta 22 --m1 13 --T_inf 320 --N 415 --dps 64 --bits 180 --hmax 2.0 --workers 4 --out data/certified_Qlo_arch_cap_X32.json

# Exact Weinstein-Aronszajn secular diagnostics & mock-zero Morse index check (Theorem 17):
python scripts/hingeB_coupled_weinstein_analysis.py
python scripts/hingeB_weinstein_mock_pert.py
```
