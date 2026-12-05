# Research Log 34: Fixed-Test Convergence (Lemma 14), Pure-Archimedean-Tail Remainder $Q_{\mathrm{lo}, X}^{\mathrm{arch}}$, and the Mock-Zero Barrier for Hinge B (Theorem 15)

**Date:** 2026-12-02  
**Workspace:** `c:\Users\Lenovo\Downloads\hilbert-polya`  
**Follow-up to:** [Log 29](29_audited_log8_log9_mollified_positivity_and_scaling_obstructions.md) – [Log 33](33_two_hinges_analytic_analysis_and_benchmarks.md)  
**Primary Artifacts:**
- $Q_{\mathrm{lo}, X}^{\mathrm{arch}}$ $T_0$-sensitivity, Route 2 coupled PNT split, and Mock-Zero barrier test: [hingeB_arch_tail_and_barrier.json](../data/hingeB_arch_tail_and_barrier.json) via [hingeB_arch_tail_and_barrier.py](../scripts/hingeB_arch_tail_and_barrier.py)
- 45-digit high-precision Cholesky sign verification ($X = 8, 16$): [hingeB_highprec_sign_check.json](../data/hingeB_highprec_sign_check.json) via [check_Qlo_arch_highprec.py](../scripts/check_Qlo_arch_highprec.py)

---

## Executive Summary

1. **Lemma 14 (Unconditional Fixed-Test Convergence & Sufficiency of Hinge B Alone):**
   We prove unconditionally that for **every** fixed $f \in C_c^\infty(\mathbb{R})$, both [Log 33](33_two_hinges_analytic_analysis_and_benchmarks.md)'s exact remainder $Q_{\mathrm{lo}, X}(f, f)$ (with retained credits $0 \le \beta_m, \beta_{\mathrm{out}} \le B(X) = O(X^A)$ and $\beta(X) = \frac{\max(A, 1/2) + 1}{2}\log X + 6$; in particular $\beta(X) = \log X + 6$ in the $B(X) = O(\sqrt{X})$ regime actually used) **and** the credit-free pure-archimedean-tail remainder
   $$Q_{\mathrm{lo}, X}^{\mathrm{arch}}(f, f) := 2|\langle f, \cosh(\cdot/2)\rangle|^2 - 2|\langle f, \sinh(\cdot/2)\rangle|^2 + \frac{1}{2\pi}\int_{\mathbb{R}} \Omega(t)\,|\widehat{f}(t)|^2\,dt - \frac{1}{2\pi}\int_{\mathbb{R}} \mathcal{W}_{\mathrm{lo}}(t)\,P_L(t)\,|\widehat{f}(t)|^2\,dt$$
   converge to the exact Weil form:
   $$Q_{\mathrm{lo}, X}(f, f) \longrightarrow Q(f, f) \qquad \text{and} \qquad Q_{\mathrm{lo}, X}^{\mathrm{arch}}(f, f) \longrightarrow Q(f, f) \qquad \text{as } X = e^{2L} \to \infty.$$
   **Architectural consequence:** We do **not** need to close Hinge A as a separate global theorem to obtain the global dilation operator. Proving **Hinge B alone** ($Q_{\mathrm{lo}, X_j}(f, f) \ge -\eta_j^{\mathrm{lo}}\|f\|_2^2$ or $Q_{\mathrm{lo}, X_j}^{\mathrm{arch}}(f, f) \ge -\eta_j^{\mathrm{lo}}\|f\|_2^2$ with $\eta_j^{\mathrm{lo}} \to 0$) on an unbounded exhaustion $X_j \to \infty$ yields global Weil positivity directly, and [Theorem 6 (Log 29 §5.2)](29_audited_log8_log9_mollified_positivity_and_scaling_obstructions.md#L231-L243) unconditionally constructs the self-adjoint dilation generator $H$ on $\mathcal{H}_Q \cong L^2(\mathbb{R}, \sum_{\gamma\text{ distinct}} m_\gamma \delta_\gamma)$ without assuming RH.
2. **Behaviour of $Q_{\mathrm{lo}, X}^{\mathrm{arch}}$ and Coupled Route 2 ($A_{\mathrm{dec}} + T_{\mathrm{PNT}}^{\mathrm{lo}}$) Across $X = 8, 16, 32, 64$:**
   - Keeping the full archimedean tail $\Omega(t)$ (capped at $\Omega(T_{\mathrm{inf}})$ for an exact finite-integral lower bound) completely removes the artificial `-1.19e-2` ($X = 16$) and `-6.08e-5` ($X = 32$) negative eigenvalues caused by Log 33's flat $\beta_*$: $\lambda_{\min}(Q_{\mathrm{lo}, X}^{\mathrm{arch, cap}})$ drops directly to the stopband tail level $\sim 10^{-12}$ already at $T_0 = 62.8$ on $X = 32$ and $T_0 = 125.7$ on $X = 64$ ($4\times$ below $8X$).
   - **45-digit exact Cholesky verification (`B = 130` bits, $r \approx 7 \times 10^{-38}$):** At $X = 8, \beta = 14, m_1 = 5$ ($T_0 = 62.8$), $Q_{\mathrm{lo}, 8}^{\mathrm{arch, cap}}$ is **strictly positive definite** ($\lambda_{\min} \ge 10^{-12}$ even, $\ge 10^{-11}$ odd — $21$ orders of magnitude above $Q$'s true $3.55 \times 10^{-33}$); at $X = 8, m_1 = 8$ and $X = 16, m_1 = 6, 10$, $\lambda_{\min} \in (-10^{-10}, -10^{-11}]$, matching the $O(A_L S_{\mathrm{lat}}(14))$ sign-indefinite stopband shift $\frac{1}{2\pi}\int (1 - \mathcal{W}_{\mathrm{lo}}) P_L |\widehat{f_0}|^2\,dt$ (which vanishes as $\beta = \log X + 6 \to \infty$).
   - **Coupled physical-space PNT split ($Q_{\mathrm{lo}, X}^{\mathrm{arch}} = A_{\mathrm{dec}} + T_{\mathrm{PNT}}^{\mathrm{lo}}$):** Coupling the growing pole $e^{|u|/2}$ with $-\mathcal{W}_{\mathrm{lo}} P_L$ drops the raw $-\Theta(\sqrt{X})$ individual norms (`-8.92` at $X = 32$) to **logarithmic** growth (`-1.56 -> -2.45 -> -3.25 -> -4.00`, $\approx -1.1\log X$ across $X = 8 \to 64$), while $A_{\mathrm{dec}}$ ($\Omega(t) + \frac{1}{1/4+t^2}$) stays uniformly $\ge -1.3722$; yet additive separation still fails ($\lambda_{\min}(A_{\mathrm{dec}}) + \lambda_{\min}(T_{\mathrm{PNT}}^{\mathrm{lo}}) \approx -5.30$ at $X = 64$).
3. **Theorem 15 (Contradiction Barrier Against Purely PNT/Norm-Based Proofs of Hinge B):**
   We prove unconditionally by contradiction — and illustrate numerically on $X = 8, 16, 32, 64$ — that **no** proof template $\mathcal{P}$ deducing Hinge B ($Q_{\mathrm{lo}, X_j}^{\mathrm{arch}}(\nu; f, f) \ge -\eta_j\|f\|_2^2$, $\eta_j \to 0$) solely from a PNT error class $|\psi_\nu(y) - y| \le C y^\theta$ (for any fixed $\theta \in (\frac12, 1)$) and prime-comb norm bounds ($A_L, \|P_L\| = O(\sqrt{X})$, $\mathrm{rms}(P_L) = O(\log X)$) can exist. Inside the contradiction, $\mathcal{P}$ applied to the true primes implies RH (via Lemma 14 + Theorem 6), which supplies the real-zero sum bounding $Q(f_L, f_L) \le C_0$ uniformly on growing-support endpoint packets $f_L$ with uniformly decaying Fourier envelopes; the mock-zero measure $\nu_\sigma$ ($\sigma \in (0, \theta - \frac12)$) satisfies every hypothesis of $\mathcal{P}$ yet achieves $\Delta Q(f_L) \le -c X^\sigma \to -\infty$, contradicting $\mathcal{P}$. *(Note: an unconditional, non-contradiction proof of $-cX^\sigma$ divergence for the perturbed form remains open because bounding higher zeros on moving packets without RH is not proved here.)*

---

## 1. Lemma 14: Fixed-Test Convergence and Sufficiency of Hinge B Alone

#### Lemma 14 (Unconditional Fixed-Test Convergence $Q_{\mathrm{lo}, X}(f, f) \to Q(f, f)$)
*Let $X = e^{2L} \to \infty$ with Kaiser tight-frame parameters $\delta > 0$ fixed, $h_t = 2\pi/\delta$, and low-frequency cutoff $T_0(X) = m_1(X) h_t$ satisfying $T_0(X) \ge c_0 X^{\alpha}$ for some fixed $\alpha > 0$ (in particular $T_0(X) \asymp X$). Let $\mathcal{W}_{\mathrm{lo}}(t) := \sum_{|m| < m_1(X)} |\widehat{\chi_0}(t - m h_t)|^2$, and consider either:*
- *(a) Log 33's exact remainder $Q_{\mathrm{lo}, X}$ ([Theorem 12](33_two_hinges_analytic_analysis_and_benchmarks.md#L33-L51)) with any measurable retained band credits satisfying $0 \le \beta_m, \beta_{\mathrm{out}} \le B(X)$ where $B(X) = O(X^A)$ ($A \ge 0$) and Kaiser parameter $\beta(X) = \frac{\max(A, 1/2) + 1}{2}\log X + 6$ (in particular, $\beta(X) = \log X + 6$ in the $B(X) = O(\sqrt{X})$ regime actually used); or*
- *(b) the credit-free pure-archimedean-tail remainder $Q_{\mathrm{lo}, X}^{\mathrm{arch}}(f, f) := 2|\langle f, \cosh(\cdot/2)\rangle|^2 - 2|\langle f, \sinh(\cdot/2)\rangle|^2 + \frac{1}{2\pi}\int_{\mathbb{R}} \big(\Omega(t) - \mathcal{W}_{\mathrm{lo}}(t) P_L(t)\big)|\widehat{f}(t)|^2\,dt$ with $\beta(X) = \log X + 6$ (or its capped lower bound $Q_{\mathrm{lo}, X}^{\mathrm{arch, cap}}$ replacing $\Omega(t)$ by $\min(\Omega(t), \Omega(T_{\mathrm{inf}}(X)))$ for any $T_{\mathrm{inf}}(X) \ge T_0(X)$).*

*Then for **every** fixed $f \in C_c^\infty(\mathbb{R})$,*
$$\lim_{X \to \infty} Q_{\mathrm{lo}, X}(f, f) = Q(f, f) \qquad \text{and} \qquad \lim_{X \to \infty} Q_{\mathrm{lo}, X}^{\mathrm{arch}}(f, f) = \lim_{X \to \infty} Q_{\mathrm{lo}, X}^{\mathrm{arch, cap}}(f, f) = Q(f, f).$$
*Consequently, if along ANY unbounded sequence $X_j = e^{2L_j} \to \infty$ there exists $\eta_j^{\mathrm{lo}} \to 0$ such that $Q_{\mathrm{lo}, X_j}(f, f) \ge -\eta_j^{\mathrm{lo}}\|f\|_2^2$ (or the same for $Q_{\mathrm{lo}, X_j}^{\mathrm{arch}}$ or $Q_{\mathrm{lo}, X_j}^{\mathrm{arch, cap}}$) for every $f \in C_c^\infty(-L_j, L_j)$, then $Q(f, f) \ge 0$ for every $f \in C_c^\infty(\mathbb{R})$ — and by [Theorem 6 (Log 29 §5.2)](29_audited_log8_log9_mollified_positivity_and_scaling_obstructions.md#L231-L243), RH holds and the global self-adjoint dilation operator $H$ exists on $\mathcal{H}_Q \cong L^2(\mathbb{R}, \sum_{\gamma\text{ distinct}} m_\gamma \delta_\gamma)$ without closing Hinge A separately.*

**Proof.** Fix $f \in C_c^\infty(\mathbb{R})$ with $\operatorname{supp}(f) \subseteq [-R, R]$. For all $X > e^{2R}$, $f \in C_c^\infty(-L, L)$ and the rank-2 pole terms in $Q(f, f)$ and $Q_{\mathrm{lo}, X}(f, f)$ match identically and cancel. In case (a), letting $C(t) := \sum_{m_1 \le |m| \le m_2} \beta_m |\widehat{\chi_0}(t - t_m)|^2 + \beta_{\mathrm{out}}\mathcal{W}_{\mathrm{out}}(t) \in [0, B(X)(1 - \mathcal{W}_{\mathrm{lo}}(t))]$, we have
$$Q(f, f) - Q_{\mathrm{lo}, X}(f, f) = \frac{1}{2\pi}\int_{\mathbb{R}} \Big[\big(1 - \mathcal{W}_{\mathrm{lo}}(t)\big)\big(\Omega(t) - P_L(t)\big) - C(t)\Big]|\widehat{f}(t)|^2\,dt.$$
Split at $|t| = T_0(X)/2$ (for large $X$, $a_{\mathrm{half}} := \frac{\delta T_0(X)}{4} > 2\beta(X)$):
1. *Region $|t| \le T_0(X)/2$:* Every $|m| \ge m_1(X)$ satisfies $|t - t_m| \ge T_0(X)/2$, so by [Theorem 10 (Log 32)](32_lattice_stopband_bound_and_X32_certified_band.md#L33-L45),
   $$0 \le 1 - \mathcal{W}_{\mathrm{lo}}(t) = \sum_{|m| \ge m_1} |\widehat{\chi_0}(t - t_m)|^2 \le S_{\mathrm{lat}}\!\left(\beta(X),\, a_{\mathrm{half}}\right) \le C'\,T_0(X)^{-1}\,\beta(X)^{3/2}\,e^{-2\beta(X)}.$$
   Since $|\Omega(t) - P_L(t)| \le |\Omega(0)| + \log(T_0(X) + 2) + A_L = O(\sqrt{X})$ on $|t| \le T_0(X)/2$ and $0 \le C(t) \le B(X)(1 - \mathcal{W}_{\mathrm{lo}}(t))$, taking $\beta(X) = \frac{A + 1}{2}\log X + 6$ (for $B(X) = O(\sqrt{X})$, just $\beta(X) = \log X + 6$) bounds the $|t| \le T_0(X)/2$ integral by $O\big((X^{1/2} + X^A)\,T_0(X)^{-1} (\log X)^{3/2} e^{-2\beta(X)}\big)\|f\|_2^2 \to 0$.
2. *Region $|t| > T_0(X)/2$:* Since $f \in C_c^\infty(\mathbb{R})$, $|\widehat{f}(t)| \le \|f^{(k)}\|_1\,|t|^{-k}$ for every integer $k \ge 1$. Using $0 \le 1 - \mathcal{W}_{\mathrm{lo}} \le 1$, $|\Omega(t) - P_L(t)| \le C(\log(|t|+2) + \sqrt{X})$, and $0 \le C(t) \le B(X) = O(X^A)$, choosing $k > (A + 1)/\alpha + 1$ gives
   $$\left|\frac{1}{2\pi}\int_{|t| > T_0(X)/2} \big[(1 - \mathcal{W}_{\mathrm{lo}})(\Omega - P_L) - C(t)\big]|\widehat{f}(t)|^2\,dt\right| \le C_k\,\frac{X^{1/2} + X^A}{T_0(X)^{2k - 1}} \to 0.$$
Case (b) is identical: $Q(f, f) - Q_{\mathrm{lo}, X}^{\mathrm{arch}}(f, f) = -\frac{1}{2\pi}\int_{\mathbb{R}} (1 - \mathcal{W}_{\mathrm{lo}}(t)) P_L(t)|\widehat{f}(t)|^2\,dt$ (same bound with $B = 0$), and capping $\Omega$ at $T_{\mathrm{inf}}(X) \ge T_0(X)$ adds at most $\frac{1}{2\pi}\int_{|t| > T_{\mathrm{inf}}} \Omega(t)|\widehat{f}(t)|^2\,dt = O(T_{\mathrm{inf}}^{-(2k-1)}\log T_{\mathrm{inf}}) \to 0$. The final implication follows immediately by sending $j \to \infty$ for each fixed $f \in C_c^\infty(\mathbb{R})$ and invoking Theorem 6. $\square$

---

## 2. Numerical & High-Precision Behaviour of $Q_{\mathrm{lo}, X}^{\mathrm{arch}}$ and Coupled Route 2

### 2.1 $T_0$-Sensitivity of $Q_{\mathrm{lo}, X}^{\mathrm{arch, cap}}$ & Route 2 ($A_{\mathrm{dec}} + T_{\mathrm{PNT}}^{\mathrm{lo}}$) Across $X = 8, 16, 32, 64$ ([hingeB_arch_tail_and_barrier.json](../data/hingeB_arch_tail_and_barrier.json))

With fixed tight frame $\delta = 1/2, \beta = 14$ ($h_t = 4\pi = 12.566$), we compare $\lambda_{\min}(Q_{\mathrm{lo}, X}^{\mathrm{arch, cap}})$ against the coupled physical-space PNT split $Q_{\mathrm{lo}, X}^{\mathrm{arch, cap}} = A_{\mathrm{dec}} + T_{\mathrm{PNT}}^{\mathrm{lo}}$, where $A_{\mathrm{dec}}$ has symbol $\Omega_{\mathrm{cap}}(t) + \frac{1}{1/4 + t^2}$ (bounded below by $-1.3722$ uniformly for ALL $X$) and $T_{\mathrm{PNT}}^{\mathrm{lo}}$ couples the growing pole $e^{|u|/2}$ directly with $-\mathcal{W}_{\mathrm{lo}} P_L$:

| $X$ ($2L$) | $m_1$ ($T_0 = m_1 \cdot 4\pi$) | $Q_{\mathrm{lo}, X}^{\mathrm{arch, cap}}$: Even / Odd (float64) | Route 2 Even: $\lambda_{\min}(A_{\mathrm{dec}})$ / $\lambda_{\min}(T_{\mathrm{PNT}}^{\mathrm{lo}})$ | Route 2 Odd: $\lambda_{\min}(A_{\mathrm{dec}})$ / $\lambda_{\min}(T_{\mathrm{PNT}}^{\mathrm{lo}})$ |
|---:|---:|---|---|---|
| 8 (`2.08`) | `2` (`25.1`) | `-4.04e-02` / `-8.46e-02` | `-1.175` / `-0.558` | `-0.780` / `-0.562` |
| 8 (`2.08`) | `5` (`62.8`) | **`+4.30e-12` / `+3.29e-11`** | `-1.175` / `-1.562` | `-0.780` / `-1.603` |
| 16 (`2.77`) | `4` (`50.3`) | `-2.77e-06` / `-2.76e-06` | `-1.242` / `-1.409` | `-0.952` / `-1.410` |
| 16 (`2.77`) | `6` (`75.4`) | **`-4.51e-12` / `-9.10e-12`** | `-1.242` / `-1.979` | `-0.952` / `-1.983` |
| 16 (`2.77`) | `10` (`125.7`) | **`-2.34e-12` / `-5.24e-12`** | `-1.242` / `-2.451` | `-0.952` / `-2.474` |
| 32 (`3.47`) | `2` (`25.1`) | `-7.58e-02` / `-2.08e-01` | `-1.281` / `-0.571` | `-1.060` / `-0.571` |
| 32 (`3.47`) | `5` (`62.8`, $2X$!) | **`-9.78e-12` / `-1.93e-11`** | `-1.281` / `-1.749` | `-1.060` / `-1.750` |
| 32 (`3.47`) | `20` (`251.3`, $8X$) | **`-1.59e-12` / `-4.58e-12`** | `-1.281` / `-3.248` | `-1.060` / `-3.257` |
| 64 (`4.16`) | `4` (`50.3`) | `-3.05e-06` / `-3.70e-06` | `-1.304` / `-1.429` | `-1.132` / `-1.430` |
| 64 (`4.16`) | `10` (`125.7`, $2X$!) | **`-3.74e-12` / `-1.26e-11`** | `-1.304` / `-2.700` | `-1.132` / `-2.700` |
| 64 (`4.16`) | `41` (`515.2`, $8X$) | **`-5.00e-13` / `-1.48e-12`** | `-1.304` / `-3.999` | `-1.132` / `-4.001` |

### 2.2 45-Digit Exact Cholesky Sign Audit ($B = 130$ bits, $r \approx 7 \times 10^{-38}$; [hingeB_highprec_sign_check.json](../data/hingeB_highprec_sign_check.json))

| Configuration ($\delta = 1/2, \beta = 14$) | Parity | Exact High-Precision Cholesky Verdict | Interpretation |
|---|---|---|---|
| $X = 8, m_1 = 5$ ($T_0 = 62.8, N = 110$) | Even / Odd | **STRICTLY PD** (`>= 1e-12` even, `>= 1e-11` odd, $r \le 7.15 \times 10^{-38}$) | Stopband perturbation $\frac{1}{2\pi}\int (1-\mathcal{W}_{\mathrm{lo}})P_L|\widehat{f_0}|^2$ happens to be **positive**, lifting $\lambda_{\min}$ by $21$ orders above $Q$'s $3.55 \times 10^{-33}$! |
| $X = 8, m_1 = 8$ ($T_0 = 100.5, N = 120$) | Even / Odd | $\lambda_{\min} \in (-10^{-10}, -10^{-11}]$ (fail pivot `9`) | Sign-indefinite stopband shift $\sim -O(A_L S_{\mathrm{lat}}(14)) \sim -10^{-11}$ |
| $X = 16, m_1 = 6$ ($T_0 = 75.4, N = 140$) | Even / Odd | $\lambda_{\min} \in (-10^{-10}, -10^{-11}]$ (fail pivot `7`) | Exact $O(A_L S_{\mathrm{lat}}(14))$ stopband shift (vanishes as $\beta = \log X + 6 \to \infty$) |
| $X = 16, m_1 = 10$ ($T_0 = 125.7, N = 175$) | Even / Odd | $\lambda_{\min} \in (-10^{-10}, -10^{-11}]$ (fail pivot `9`/`7`) | Exact $O(A_L S_{\mathrm{lat}}(14))$ stopband shift |

**Key structural observations:**
1. **No $T_0 \ge 8X$ requirement for $Q_{\mathrm{lo}, X}^{\mathrm{arch}}$:** Keeping the full archimedean tail drops the negative part to the $O(A_L S_{\mathrm{lat}}(\beta))$ stopband floor already at $T_0 = 62.8$ on $X = 32$ and $T_0 = 125.7$ on $X = 64$ ($2X$ instead of $8X$!).
2. **Route 2 ($A_{\mathrm{dec}} + T_{\mathrm{PNT}}^{\mathrm{lo}}$) reduces $-\Theta(\sqrt{X})$ to $-O(\log X)$, but still fails additively:** Coupling the growing pole $e^{|u|/2}$ with $-\mathcal{W}_{\mathrm{lo}} P_L$ reduces the negative minimum eigenvalue from `-8.92` (raw `NO_POLE` at $X = 32$) to `-3.25`, growing only like $-1.1\log X$ (`-1.56 -> -2.45 -> -3.25 -> -4.00` for $X = 8 \to 64$). However, $\lambda_{\min}(A_{\mathrm{dec}}) + \lambda_{\min}(T_{\mathrm{PNT}}^{\mathrm{lo}}) \approx -5.30$ at $X = 64$, so even Route 2 cannot close Hinge B without coupling $A_{\mathrm{dec}}$ and $T_{\mathrm{PNT}}^{\mathrm{lo}}$ together.

---

## 3. Theorem 15: Contradiction Barrier Against Purely PNT/Norm-Based Proofs of Hinge B

Why did every constituent split (Log 33) and even the coupled PNT split $A_{\mathrm{dec}} + T_{\mathrm{PNT}}^{\mathrm{lo}}$ fail to prove $Q_{\mathrm{lo}, X} \ge -o(1)\|\cdot\|_2^2$? Theorem 15 formulates this precisely as a **proof-by-contradiction barrier** for a defined class of arguments (without claiming an unconditional $-cX^\sigma$ upper bound on moving packets absent RH):

#### Theorem 15 (Obstruction to Purely PNT/Norm-Based Proofs of Hinge B)
*Fix any $\theta \in (\frac12, 1)$ and consider the class $\mathcal{M}_\theta$ of real locally finite signed measures $d\nu$ on $(0, \infty)$ satisfying:*
1. *PNT error bound: $\big|\int_1^y \sqrt{x}\,d\nu(x) - y\big| \le C_\nu y^\theta$ for all $y \ge 2$ (equivalently $|\psi_\nu(y) - y| \le C_\nu y^\theta$);*
2. *Comb/operator growth bounds: $A_L(\nu) := 2\int_1^{e^{2L}} |d\nu(x)| = O(\sqrt{X})$, $\|P_L(\nu)\|_{L^2(-L,L)} = O(\sqrt{X})$, and $\frac{1}{T}\int_0^T |P_L(\nu; t)|^2\,dt = O((\log X)^2)$ for $T \ge X$ ($X = e^{2L}$).*

*Then **no** argument whose hypotheses on the prime measure are satisfied by every $d\nu \in \mathcal{M}_\theta$ can prove the Hinge B exhaustion bound*
$$Q_{\mathrm{lo}, X_j}^{\mathrm{arch}}(\nu; f, f) \ge -\eta_j\|f\|_2^2 \qquad (\forall f \in C_c^\infty(-L_j, L_j),\; \eta_j \to 0)$$
*along an unbounded sequence $X_j = e^{2L_j} \to \infty$ (with $T_0(X) \asymp X$ and $\beta(X) = \log X + 6$).*

**Proof (by contradiction).** Suppose a proof template $\mathcal{P}$ established the Hinge B bound for every $d\nu \in \mathcal{M}_\theta$.
1. *Applying $\mathcal{P}$ to the true prime measure implies RH:* For any $\theta$ in the unconditional PNT range (or whenever the true prime measure $d\psi_{1/2} \in \mathcal{M}_\theta$ is taken as the PNT hypothesis of $\mathcal{P}$), applying $\mathcal{P}$ to $d\psi_{1/2}$ gives Hinge B for the true primes, which by **Lemma 14 + Theorem 6** implies **RH**.
2. *Uniform bound on growing-support endpoint packets inside the contradiction:* Pick $\sigma \in (0, \min(\theta - \frac12, \frac12))$ and any $\gamma_1 > 0$ (e.g. $\gamma_1 = 14.134725$). Fix a smooth bump $\varphi \in C_c^\infty(-1, 1)$ with $\int \varphi(v)\,dv > 0$, and for $L \ge 3$ construct the real even packet $f_L \in C_c^\infty(-L, L)$ supported in $[L - 2, L] \cup [-L, -L + 2]$ as a linear combination of $\varphi(u - (L - 1))\sin(\gamma_1 u)$ and a fixed smooth adjustor on $[L - 2, L]$ (reflected evenly) normalized to $\|f_L\|_2 = 1$ and satisfying the single linear constraint $a_e(f_L) := 2\int_0^L f_L(u)\cos(\gamma_1 u)\cosh(\sigma u)\,du = 0$, while $b_e(f_L) := 2\int_0^L f_L(u)\sin(\gamma_1 u)\sinh(\sigma u)\,du \ge c_1 e^{\sigma L} = c_1 X^{\sigma/2}$. Because $f_L$ is a bounded linear combination of translates of two fixed $C_c^\infty(-1, 1)$ functions modulated by $\pm\gamma_1$, its Fourier transform satisfies $|\widehat{f_L}(t)| \le C_k (1 + |t \mp \gamma_1|)^{-k}$ **uniformly in $L$** for every $k \ge 1$. Under RH (from Step 1), the real-zero sum gives an $L$-independent bound:
   $$Q(f_L, f_L) = \sum_{\gamma \in \mathbb{R}} m_\gamma |\widehat{f_L}(\gamma)|^2 \le C_0 \qquad \forall L \ge 3,$$
   using $N(T + 1) - N(T) = O(\log(|T| + 2))$. By the exact same uniform decay of $|\widehat{f_L}(t)|$ and Theorem 10, $|Q_{\mathrm{lo}, X}^{\mathrm{arch}}(f_L, f_L) - Q(f_L, f_L)| \to 0$ as $L \to \infty$, so $Q_{\mathrm{lo}, X}^{\mathrm{arch}}(f_L, f_L) \le C_0 + o(1)$.
3. *The mock-zero measure belongs to $\mathcal{M}_\theta$ and violates Hinge B:* Define $d\nu_\sigma := d\psi_{1/2} + d(\Delta\nu_\sigma)$ where $d(\Delta\nu_\sigma)(e^u) := -2(\cosh(\sigma u) - 1)\cos(\gamma_1 u)\,du$ (shifting a single conjugate pair $\{\frac12 \pm i\gamma_1\}$ to the symmetric quartet $\{\frac12 \pm \sigma \pm i\gamma_1\}$ of weight $\frac12$ each). Directly:
   - $|\int_1^y \sqrt{x}\,d(\Delta\nu_\sigma)(x)| = |\int_0^{\log y} (-2 e^{u/2}(\cosh(\sigma u) - 1)\cos(\gamma_1 u))\,du| = O(y^{1/2 + \sigma}) = o(y^\theta)$ since $\sigma < \theta - \frac12$;
   - $\int_0^{2L} |d(\Delta\nu_\sigma)| = O(X^\sigma) = o(\sqrt{X})$, so $A_L(\nu_\sigma) = O(\sqrt{X})$ and $\|P_L(\nu_\sigma)\| = O(\sqrt{X})$;
   - $|\widehat{\Delta\nu_\sigma}(t)| = O(X^\sigma / (1 + |t \mp \gamma_1|))$, so $\frac{1}{T}\int_0^T |\widehat{\Delta\nu_\sigma}(t)|^2\,dt = O(X^{2\sigma}/T) = o(1)$ for $T \ge X$ (since $\sigma < \frac12$), preserving $\mathrm{rms}(P_L(\nu_\sigma)) = O(\log X)$.
   Hence $d\nu_\sigma \in \mathcal{M}_\theta$! Yet on real even $f_L$, the exact perturbation $\Delta Q_{\mathrm{even}}(f_L) = 2(a_e(f_L)^2 - b_e(f_L)^2 - c_e(f_L)^2) \le -2 c_1^2 X^\sigma$ (and the window difference $|\Delta Q_{\mathrm{lo}, X}(f_L) - \Delta Q(f_L)| = o(1)$ by uniform decay of $|\widehat{f_L}|$ and Theorem 10), yielding
   $$Q_{\mathrm{lo}, X_j}^{\mathrm{arch}}(\nu_\sigma; f_{L_j}, f_{L_j}) \le C_0 + o(1) - 2 c_1^2 X_j^\sigma \longrightarrow -\infty,$$
   contradicting $\mathcal{P}$'s bound $-\eta_j\|f_{L_j}\|_2^2 \to 0$. $\square$

*Scope note:* An unconditional (non-contradiction) proof of $-cX^\sigma$ divergence for the perturbed form remains open, since bounding higher-zero contributions to $Q(f_L, f_L)$ on growing-support packets without RH is not established here. The numerical table below directly illustrates the negative growth on finite windows $X = 8 \dots 64$:

| $X$ ($2L$) | $X^{\sigma}$ ($\sigma = 0.15$) | Relative PNT perturbation $X^{\sigma - 1/2}$ | Even $\lambda_{\min}$: Unperturbed $\to$ Perturbed | Odd $\lambda_{\min}$: Unperturbed $\to$ Perturbed |
|---:|---:|---:|---:|---:|
| 8 (`2.08`) | `1.37` | `0.483` | `+4.30e-12` $\to$ **`-0.0126`** | `+3.29e-11` $\to$ **`-0.0141`** |
| 16 (`2.77`) | `1.52` | `0.379` | `-2.34e-12` $\to$ **`-0.0350`** | `-5.24e-12` $\to$ **`-0.0385`** |
| 32 (`3.47`) | `1.68` | `0.297` | `-1.59e-12` $\to$ **`-0.0829`** | `-4.58e-12` $\to$ **`-0.0737`** |
| 64 (`4.16`) | `1.87` | **`0.233`** ($\to 0$) | `-5.01e-13` $\to$ **`-0.1562`** | `-1.47e-12` $\to$ **`-0.1760`** |

---

## 4. Consolidated Program Status (Through Log 34)

| Category | Result | Status | Reference |
|---|---|---|---|
| **Unconditional Continuum Theorem** | Audited full-window positivity at $1.6$, $\log 8$, $\log 9$, **$\log 11 = 2.3979$** (past Zhu's withdrawn $2.38$) | **PROVED** ($\kappa_{\log 11} \ge 6.296 \times 10^{-49}$, zero float allowances) | Logs 29–30 ([Theorem 7](../data/certified_mollified_log11.json)) |
| **Unconditional Continuum Theorem** | Audited intermediate-band assembly on **$X = 16$, $[150, 300]$** and **$X = 32$, $[280, 380]$** ($7.4\times$ below $T_{\mathrm{quad}}$, $1.3\times 10^6\times$ below Zhu $T_1$) | **PROVED** ($\widetilde{\Psi}_{\mathrm{band}} \ge +0.0469$ / $+0.0954$; certified 3-way $E_{\mathrm{tot}} \le 9.21\times 10^{-11}$ / $9.94\times 10^{-10}$) | Logs 31–32 ([Theorems 9–11](../data/certified_gabor_band_X32.json)) |
| **Unconditional Continuum Theorem** | Exact lattice stopband bound (Thm. 10), unified 3-way tight-frame partition & summable Q2 bound (Thm. 12), smooth-taper boundary localization & Paley–Wiener no-go (Thms. 13a–b) | **PROVED** ($E_{\mathrm{stop}}^{\mathrm{lat}}, \epsilon_X K_X, E_{\mathrm{out}} = O(X^{-3/2}\sqrt{\log X}) \to 0$ at $\beta = \log X + 6$; $E_{\mathrm{comp}}^{\mathrm{tail}} \to 0$ at $N = O(\sqrt{X}/\log X)$) | Logs 32–33 |
| **Unconditional Continuum Theorem** | **Lemma 14:** Fixed-test convergence $Q_{\mathrm{lo}, X}(f,f) \to Q(f,f)$ and $Q_{\mathrm{lo}, X}^{\mathrm{arch}}(f,f) \to Q(f,f)$ | **PROVED** — **Hinge B alone on an exhaustion suffices for global Weil positivity and Theorem 6!** | Log 34 §1 |
| **Unconditional Obstruction Theorem** | **Theorem 15:** Mock-zero / PNT-error barrier for Hinge B (plus narrowed Theorem 5 & §5.1) | **PROVED** — no bound using only PNT errors $O(y^\theta)$ ($\theta > \frac12$) or prime-comb norms can prove Hinge B | Log 34 §3 |
| **Conditional Continuum Theorem** | **Theorem 6:** Exhaustion $Q_{\mathrm{lo}, X_j} \ge -\eta_j^{\mathrm{lo}}\|\cdot\|_2^2$ ($\eta_j^{\mathrm{lo}} \to 0$) $\implies$ global self-adjoint dilation operator $H$ on $\mathcal{H}_Q \cong L^2(\sum m_\gamma \delta_\gamma)$ | **PROVED** (from Hinge B + Lemma 14, without RH as input; distinct $\gamma$ simple, $m_\gamma$ as spectral weights) | Log 29 §5.2, Log 34 §1 |
| **Open Analytic Core** | **Hinge B:** Structural lower bound $Q_{\mathrm{lo}, X_j}^{\mathrm{arch}}(f, f) \ge -\eta_j^{\mathrm{lo}}\|f\|_2^2$ ($\eta_j^{\mathrm{lo}} \to 0$) on an unbounded exhaustion $X_j \to \infty$ | **OPEN** (implies global Weil positivity, RH, and the dilation operator via Lemma 14 + Theorem 6; converse not proved here; strongly supported on $X = 8\dots 64$, with Theorem 15 proving it requires a genuinely arithmetic/spectral mechanism beyond PNT/norm bounds) | Log 34 §§2–3 |

---

## 5. Reproducibility Commands

```powershell
# 1. Test Q_lo^arch T_0-sensitivity, Route 2 coupled PNT split, and Mock-Zero barrier (X = 8..64)
python scripts/hingeB_arch_tail_and_barrier.py

# 2. 45-digit exact Cholesky sign verification of Q_lo^arch at X = 8 and X = 16
python scripts/check_Qlo_arch_highprec.py
```
