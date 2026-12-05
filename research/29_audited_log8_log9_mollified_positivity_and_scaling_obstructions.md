# 29. Audited Continuum Positivity at $\log 8$ and $\log 9$, Exact Spline-Pencil Simplicity, Mollified High-Pass Prime Compression, and Global Scaling Obstructions

Date: 2026-12-02. Continues Logs 25–28 from `C:\Users\Lenovo\Downloads\hilbert`. All new code and certified outputs live in `c:\Users\Lenovo\Downloads\hilbert-polya`:
- Scripts: [`scripts/rigorous_building_blocks.py`](../scripts/rigorous_building_blocks.py), [`scripts/exact_int_linalg.py`](../scripts/exact_int_linalg.py), [`scripts/certified_window_positivity.py`](../scripts/certified_window_positivity.py), [`scripts/certified_spline_simplicity.py`](../scripts/certified_spline_simplicity.py), [`scripts/certified_mollified_log9.py`](../scripts/certified_mollified_log9.py), [`scripts/scaling_positivity_analysis.py`](../scripts/scaling_positivity_analysis.py), [`scripts/test_physical_coupling_and_dips.py`](../scripts/test_physical_coupling_and_dips.py), [`scripts/test_mollified_fast.py`](../scripts/test_mollified_fast.py).
- Certified data: [`data/certified_window_positivity.json`](../data/certified_window_positivity.json), [`data/certified_spline_simplicity.json`](../data/certified_spline_simplicity.json), [`data/certified_mollified_log9.json`](../data/certified_mollified_log9.json), [`data/scaling_positivity_analysis.json`](../data/scaling_positivity_analysis.json), [`data/physical_coupling_diagnostic.json`](../data/physical_coupling_diagnostic.json), [`data/mollified_prime_bound_tests.json`](../data/mollified_prime_bound_tests.json).

---

## Executive Summary

1. **Log 28's $\log 8$ error audit is closed — and a real bug in Log 28 was caught and fixed.** Auditing `window_certificate_probe.py` identified six gaps, including a missing factor of $\rho^2$ in Trefethen ATAP Theorem 19.3 (line 148, up to $44\times$ on $[0, 4]$), uncertified Gauss–Legendre nodes/weights, uncertified digamma and comb evaluations replaced by a heuristic `e_float`, uncertified Miller spherical Bessel recurrence/normalization, uncertified pole/tail constants, and uncertified spline-pencil entries. Every gap has been eliminated via self-contained `mpmath.iv` enclosures, a zero-wrapping Lyapunov + Green's-function + Nicholson/Casoratian spherical Bessel ball certification, and bit-for-bit exact 18-bit chunked BLAS + integer Cholesky residual verification.
   - **Control (support $1.6$, $L=0.8$, $T^\sharp=200$, $N=200$):** reproduced with zero floating-point allowances: $\kappa_{\mathrm{even}} = 1.0174127 \times 10^{-17}$, $\kappa_{\mathrm{odd}} = 1.1296421 \times 10^{-14}$ ($c_{\mathrm{err}} = 4.19 \times 10^{-46}$, exact residual $r = 6.70 \times 10^{-53}$).
   - **Theorem 1 (audited continuum positivity at total support length $\log 8 = 2.07944$):** For every complex $f \in L^2(-\tfrac12\log 8, \tfrac12\log 8)$,
     $$Q(f, f) \ge 3.5482566 \times 10^{-33}\, \|f\|_2^2$$
     (even: $3.5482566 \times 10^{-33}$; odd: $9.7615757 \times 10^{-30}$; $T^\sharp = 1560$, $\beta^* = 0.2$ certified on $[1560, 2674]$ via 2244 `mp.iv` intervals and on $[2674, \infty)$ analytically, $N = 1183$, $c_{\mathrm{err}} = 1.96 \times 10^{-49}$, exact residual $r = 5.27 \times 10^{-58}$). This improves Log 28's un-audited $2.37 \times 10^{-33}$ by $50\%$ while removing all heuristic allowances.

2. **Exact spline-pencil simplicity on $[0, \log 8]$ is unconditionally certified (Theorem 2).** Enclosing the exact cubic B-spline Toeplitz pencils $(G, B)$ in `mp.iv` (entry widths $\le 2.43 \times 10^{-44}$ for $G$, $\le 1.32 \times 10^{-82}$ for $B$) and applying Courant–Fischer with exact integer Cholesky on an explicit rank-$(n-1)$ complement proves:
   - $q = 15$ ($n = 42$): $\lambda_1(G, B) \le 2.843073001 \times 10^{-12} < 4.689346683 \times 10^{-11} < \lambda_2(G, B)$ ($\lambda_2/\lambda_1 > 16.4939$).
   - $q = 20$ ($n = 57$): $\lambda_1(G, B) \le 3.136133162 \times 10^{-13} < 5.740546302 \times 10^{-12} < \lambda_2(G, B)$ ($\lambda_2/\lambda_1 > 18.3045$).
   Combined with Theorem 1 ($\lambda_1 \ge 3.548 \times 10^{-33} > 0$), **both** hypotheses of Log 27's finite rank-$(n-1)$ unitary shift on $G - \varepsilon B$ are unconditionally proved on the exact $\log 8$ spline pencils.

3. **New continuum quadratic-form reduction (Theorem 3) and audited extension to $\log 9$ (Theorem 4).** Replacing Zhu's worst-case pointwise prime-comb mass $A_L = 2\sum_{n < e^{2L}} \Lambda(n)/\sqrt{n} \sim 4e^L$ by the physical-space Schur bound $M_{L, \delta}^{\mathrm{Schur}} \le \frac12 A_L \sim 2e^L$ via a compactly supported Kaiser–sinc high-pass decomposition $g = f - \psi * f$ ($\operatorname{supp}\psi \subseteq [-\delta/2, \delta/2]$) yields an exact continuum lower bound on all of $L^2(-L, L)$ with **zero** boundary-jump coupling and a closed-form analytic tail bound on all of $[T^\sharp, \infty)$.
   - This slashes the coercivity cutoff $T^\sharp$ below Zhu's pointwise barrier $T_1 = 2\pi e^{A_L}$ ($T^\sharp = 420$ vs $502.4$ at $\log 7$; $T^\sharp = 620, N=490$ vs $T_1 = 2187.1$, Log 28 $N=2199$ at $\log 8$).
   - **Theorem 4 (audited continuum positivity at total support length $\log 9 = 2.19722$, comb $n \in \{2,3,4,5,7,8\}$):** At $T^\sharp = 720, N = 620$ ($5\times$ below Zhu's $T_1 = 3570.5$ and $4.3\times$ below Zhu §7's last dip $t = 3100$), for every complex $f \in L^2(-\tfrac12\log 9, \tfrac12\log 9)$,
     $$Q(f, f) \ge 1.9722215 \times 10^{-38}\, \|f\|_2^2$$
     (even: $1.9722215 \times 10^{-38}$; odd: $7.7242699 \times 10^{-35}$; $c_{\mathrm{err}} = 2.71 \times 10^{-55}$; exact residual $r = 2.49 \times 10^{-64}$).

4. **Global scaling remains open, with precisely narrowed obstructions (Theorem 5 & Section 5.1).**
   - Even at the quadratic-form level, $\|P_L\|_{L^2(-L,L)} \sim e^L = \frac14 A_L$ (asymptotically attained by the pole vector $\cosh(u/2)$, inner product $0.9975$ at $X=128$).
   - Modulated **Kronecker resonance wavepackets** $f_k(u) = e^{i t_k u}\phi_{\max}(u)$ supported in $[-L, L]$ satisfy $\langle P_L f_k, f_k\rangle / \|f_k\|_2^2 \to \|P_L\|_{L^2(-L,L)}$ while $K_{\mathrm{pole}}(f_k, f_k) = O(t_k^{-2}) \to 0$ (verified at $t_0 = 3099.90$ on $\log 8$: $97.8\%$ of $\|P_L\|$ with $K_{\mathrm{pole}} = 3.38 \times 10^{-4}$). This rules out any **frequency-independent** tail constant $C_L < \|P_L\|$ valid on the entire high-frequency tail $|t| > T$, and exposes a finite-grid trap on the pole-orthogonal complement. It does **not** by itself rule out smaller cutoffs obtained by controlling $P_L(t)$ (or the bandwidth-localized prime form) against $\Omega(t)$ at the *same* $t$ inside the intermediate band $[T^\sharp, 2\pi e^{\|P_L\|}]$ (investigated in Log 30).
   - A negative pointwise symbol $\Psi_L(t) < 0$ rules out a positive **Fourier-multiplier / pointwise-symbol** realization (and additive sums of positive local-symbol place operators, alongside the specific additive Sonin constructions ruled out in Logs 19–24). It does **not** by itself rule out nonlocal positive maps $J$ (or nonlocal place maps) that encode the pole–prime–archimedean cancellation without a pointwise nonnegative symbol.
   - Conditional on an exhaustion bound $Q|_{[-L_j, L_j]} \ge -\eta_j\|\cdot\|_2^2$ ($\eta_j \to 0, L_j \to \infty$), the complete passage to the global self-adjoint dilation generator $H$ on $\mathcal{H}_Q \cong L^2(\sum_\gamma m_\gamma \delta_\gamma)$ is proved (Theorem 6), with explicit accounting of the spectral-weight vs eigenspace-dimension multiplicity limitation.

---

## 1. Conventions and Novelty Boundaries

### 1.1 Exact Conventions
For $f, g \in C_c^\infty(\mathbb{R})$ (or $L^2(-L, L)$), fix the Fourier transform $\widehat{f}(s) = \int_{\mathbb{R}} f(u) e^{-isu}\,du$, involution $\widetilde{g}(u) = \overline{g(-u)}$, and translation $(T_t f)(u) = f(u - t)$ (so $\widehat{T_t f}(s) = e^{-its}\widehat{f}(s)$). Let $Q(f, g) = W(f * \widetilde{g})$ be the sesquilinear Weil form (linear in $f$, conjugate-linear in $g$), assembled purely from the geometric explicit formula:
$$Q(f, f) = 2\operatorname{Re}\!\big(\widehat{f}(i/2)\overline{\widehat{f}(-i/2)}\big) + \frac{1}{2\pi}\int_{\mathbb{R}} |\widehat{f}(t)|^2 \Omega(t)\,dt - \sum_{n \ge 2} \frac{\Lambda(n)}{\sqrt{n}}\big((f*\widetilde{f})(\log n) + (f*\widetilde{f})(-\log n)\big),$$
where $\Omega(t) = \operatorname{Re}\psi(\tfrac14 + \tfrac{it}{2}) - \log\pi$. For $\operatorname{supp}(f) \subseteq [-L, L]$, the autocorrelation $f * \widetilde{f}$ is supported in $[-2L, 2L]$ and vanishes at $\pm 2L$, so only prime powers $2 \le n < e^{2L}$ contribute:
$$P_L(t) = \sum_{2 \le n < e^{2L}} \frac{2\Lambda(n)}{\sqrt{n}}\cos(t\log n), \qquad A_L = \sum_{2 \le n < e^{2L}} \frac{2\Lambda(n)}{\sqrt{n}}, \qquad \Psi_L(t) = \Omega(t) - P_L(t).$$
Since $W$ is real and even, for complex $f = u + iv$ we have $Q(f, f) = Q(u, u) + Q(v, v)$, and for real $f = f_e + f_o$ (even + odd), $Q(f, f) = Q(f_e, f_e) + Q(f_o, f_o)$ with pole terms $+2(\int_{-L}^L f_e \cosh\tfrac{x}{2}\,dx)^2$ (even) and $-2(\int_{-L}^L f_o \sinh\tfrac{x}{2}\,dx)^2$ (odd).

On the spectral side (kept strictly as a target identity, never an input to positivity), with complex spectral parameter $s_\rho = (\rho - \frac12)/i$:
$$Q(f, g) = \sum_\rho m_\rho\, \widehat{f}\!\left(\frac{\rho - \tfrac12}{i}\right) \overline{\widehat{g}\!\left(\frac{\overline{\rho} - \tfrac12}{i}\right)}.$$

### 1.2 Novelty Relative to Zhu and Suzuki
- **Zhu (arXiv:2608.24827 v2):** Introduces the one-stroke reduction (Theorem 1.1, Lemma 3.1, parity treatment Lemma 6.1, and §7 interval symbol refinement) and certifies $Q(f) \ge 8.9 \times 10^{-18}\|f\|_2^2$ on support $1.6$ ($L = 0.8$), retracting a larger $2.38$ calculation.
  - **New here:** (i) fully audited zero-heuristic continuum positivity theorems at total support lengths $\log 8 = 2.0794$ ($\kappa = 3.548 \times 10^{-33}$) and $\log 9 = 2.1972$ ($\kappa = 1.972 \times 10^{-38}$); (ii) the **mollified high-pass prime-compression reduction** (Theorem 3), which replaces Zhu's optimal pointwise comb constant $A_L$ by the physical-space Schur/operator norm $M_{L,\delta} \le \frac12 A_L$ on the entire form domain $L^2(-L, L)$ with closed-form analytic tail control on $[T^\sharp, \infty)$; (iii) the sharp asymptotic norm $\|P_L\|_{L^2(-L,L)} \sim e^L = \frac14 A_L$ and the Kronecker wavepacket obstruction proving why even quadratic-form prime compression remains doubly exponential without Diophantine / zero-free-region input.
- **Suzuki (arXiv:2301.00421, arXiv:2611.33001):** Constructs the global RH Weil–de Branges Hilbert space (2301.00421) and local self-adjoint differentiation extensions / canonical-system Hamiltonians on $(-a, a)$ assuming local positivity of $Q$ (2611.33001).
  - **New / relation here:** Theorems 1 and 4 unconditionally verify Suzuki's local positivity hypothesis up to $a = \frac12\log 9 = 1.0986$, making Suzuki's local differentiation extensions and canonical-system Hamiltonian unconditional on $(-\frac12\log 9, \frac12\log 9)$. Separately, Theorem 2 unconditionally certifies the exact spline-pencil simplicity needed for Log 27's finite rank-$(n-1)$ unitary shifts on $G - \varepsilon B$ at $\log 8$; those shifted finite unitaries remain distinct from Suzuki's unshifted local differentiation operators.

---

## 2. Audit of Log 28 (`window_certificate_probe.py`) and Elimination of All Floating-Point Allowances

### 2.1 Exact Gaps Found in Log 28
Inspecting `C:\Users\Lenovo\Downloads\hilbert\scripts\window_certificate_probe.py` line by line revealed six gaps between its exact integer Cholesky check and an unconditional continuum theorem:

1. **Bug in Trefethen ATAP Theorem 19.3 quadrature bound (line 148):**
   Log 28 computed $\frac{64 h M_{\mathrm{sym}} M_{\mathrm{bes}}}{15(\rho^2 - 1)\rho^{2n}}$ instead of the exact Theorem 19.3 bound $\frac{64 h M_{\mathrm{sym}} M_{\mathrm{bes}}}{15(1 - \rho^{-2})\rho^{2n}} = \frac{64 h M_{\mathrm{sym}} M_{\mathrm{bes}}\,\rho^2}{15(\rho^2 - 1)\rho^{2n}}$, omitting a factor of $\rho^2$ ($\rho^2 = 4$ on $[4, T^\sharp]$ and $\rho^2 \approx 44$ on $[0, 4]$). It was also evaluated in unrounded `float64`. (In Log 28's $\log 8$ run, $e_Q \sim 10^{-65}$ sat far below rounding $\sim 10^{-52}$, so the final bound was numerically unaffected, but the inequality as coded was invalid.)
2. **Uncertified Gauss–Legendre nodes & weights (lines 81–116):** Floating-point Newton iterates without root-isolation proof or weight enclosures.
3. **Uncertified digamma & comb weights (lines 73–74, 397, 449):** Evaluated via floating-point `mp.digamma`, `mp.cos`, `mp.log`, with an unproved heuristic `e_float = 10**(-(dps+15)) * (Wabs * Vmax**2 + 1) * 10`.
4. **Uncertified Miller spherical Bessel recurrence (lines 181–215):** No proved bound on (a) irregular $y_n$ contamination from starting at $n_s$, (b) accumulated integer shift rounding across $n_s$ backward steps, or (c) floating-point $j_0/j_1$ normalization; `e_round` assumed $|j_n - \tilde{j}_n 2^{-B}| \le 2^{-B}$ without proof.
5. **Uncertified pole vector & tail bounds (lines 321–348, 408):** Floating-point `mp.besseli`, `mp.loggamma`, `mp.e` without outward rounding.
6. **Uncertified spline-pencil simplicity (lines 490–535):** Checked only on floating-point computed matrices at 100 digits, relying on an unproved $10^{-61}$ cross-check rather than an entrywise enclosure of the exact spline Gram matrices.

### 2.2 Self-Contained Rigorous Replacements Implemented
Every component is now independently proved and enclosed in `scripts/rigorous_building_blocks.py` and `scripts/exact_int_linalg.py`:

- **Self-contained proof of Zhu Lemma 3.1 & `mp.iv` digamma (`iv_re_digamma_quarter`):**
  By Binet's second formula ($\operatorname{Re} w > 0$), $\psi(w) = \log w - \frac{1}{2w} - 2\int_0^\infty \frac{x\,dx}{(x^2+w^2)(e^{2\pi x}-1)}$. Shifting $z = \frac14 + \frac{it}{2}$ to $w = z + M = a + ib$ and expanding $(x^2+w^2)^{-1}$ to order $m$ gives
  $$\psi(w) = \log w - \frac{1}{2w} - \sum_{j=1}^m \frac{B_{2j}}{2j\,w^{2j}} + R_m(w), \qquad |R_m(w)| \le \frac{|B_{2m+2}|}{2(m+1)|w|^{2m} D(w)},$$
  where $D(w) = \min_{x \ge 0}|x^2+w^2| = a^2 + b^2$ if $a \ge |b|$ and $2a|b|$ if $a < |b|$ (exact). Setting $M = 1, m = 0$ immediately proves for all $t \ge 15/4$:
  $$\operatorname{Re}\psi(\tfrac14 + \tfrac{it}{2}) - \log\pi \ge \log\!\left(\frac{t}{2\pi}\right) - \frac{7}{2t^2} - \frac{1}{15t} \ge \log\!\left(\frac{t}{2\pi}\right) - \frac{1}{t}.$$
  Setting $M = 50, m = 24$ with exact rational Bernoulli numbers gives rigorous `mp.iv` enclosures of width $\le 2.63 \times 10^{-62}$ across $t \in [0, 3000]$ with zero calls to `mp.digamma`.
- **Certified Gauss–Legendre nodes & weights (`gauss_legendre_certified`):**
  Every positive root $x_i \in (0, 1)$ is bracketed by $[x_i - d, x_i + d]$ with $P_n(x_i - d)$ and $P_n(x_i + d)$ certified to have strictly opposite signs in `mp.iv` (IVT) and strictly disjoint brackets (accounting for all $n$ roots of $\deg P_n = n$). To avoid recurrence widening on the input width $2d$ when computing $P_n'([x_i - d, x_i + d])$, we evaluate $P_n'(x_i)$ at the midpoint in `mp.iv` and add the exact Legendre Mean Value Theorem radius $d \cdot \max_{[-1,1]}|P_n''| = d\,(n-1)n(n+1)(n+2)/8$.
- **Corrected Trefethen ATAP Theorem 19.3 (`panel_bound_iv`):**
  Includes the exact factor $\rho^2$ ($\frac{64 h M \rho^2}{15(\rho^2 - 1)\rho^{2n}}$) and evaluates all bounds with outward rounding in `mp.iv`.
- **Zero-wrapping spherical Bessel ball certification (`sph_bessel_certified_ball`):**
  Let $e_n = J_n - u_n(x)$ be the rounding error of the integer Miller backward recurrence $J_{n-1} = \lfloor (2n+1)\,\text{invx\_mid}\,J_n / 2^G \rfloor - J_{n+1}$ ($u_{n_s}=2^B, u_{n_s+1}=0$). Then $e_{n-1} - \frac{2n+1}{x} e_n + e_{n+1} = \delta_n$ with exact forcing bound $|\delta_n| \le \Delta_n := \lceil (2n+1)\,\text{invx\_rad}\,|J_n|/2^G \rceil + 1$. Naive interval propagation suffers exponential wrapping ($10^{535}$ at $x = 1622$) in the oscillatory zone. We eliminate wrapping completely via a three-zone exact proof:
  1. *Monotone zone ($n \ge N_1 + 1$, $(2n+1)/x_{\mathrm{hi}} > 2$):* The discrete Green's function $G(n, k)$ is strictly positive, so the exact upper recurrence $U_{n-1} = \lceil(2n+1)\,\text{invx\_hi}\,U_n/2^G\rceil - U_{n+1} + \Delta_n$ satisfies $|e_n| \le U_n$ with zero wrapping blowup.
  2. *Turning-point bridge ($N_0 < n \le N_1$, $\le 3$ steps):* Standard triangle bound.
  3. *Oscillatory zone ($0 \le n \le N_0$, $c_n = (2n+1)/(2x_{\mathrm{lo}}) < 1$):* Define the quadratic energy $Q_n(a, b) = a^2 - 2c_n ab + b^2$. The homogeneous recurrence is an exact $Q_n$-isometry ($Q_n(e_{n-1}^0, e_n) = Q_n(e_n, e_{n+1})$), and identically for all $a, b \in \mathbb{R}$,
     $$(1 - c_n) Q_{n-1}(a, b) - (1 - c_{n-1}) Q_n(a, b) = -\frac{1}{x}(a - b)^2 \le 0.$$
     Hence the Hilbert norm $\|(a, b)\|_n := \sqrt{Q_n(a, b)/(1 - c_n)} \ge \max(|a|, |b|)$ is **non-expanding** across the entire oscillatory zone, giving the $O(1)$ integral bound $|e_n| \le W_{N_0} + (\max_{k \le N_0} \Delta_k)(2x_{\mathrm{lo}} + \sqrt{2x_{\mathrm{lo}}})$.
  4. *Analytic truncation bound:* Using the exact Casoratian $j_n y_{n-1} - j_{n-1} y_n = x^{-2}$ and Nicholson's strictly positive sum $j_m(x)^2 + y_m(x)^2 = x^{-2}\sum_{k=0}^m \frac{(2k)!(m+k)!}{(k!)^2(m-k)!(2x)^{2k}}$ (monotone in $m$, bounded below at $m = n_s+1$ by its peak term $k_m^*$ and above at $n = n_t$ by the unimodal envelope $U_k = \frac{(n_t+k)!}{(n_t-k)! x^{2k}}$ via Robbins Stirling bounds in `mp.iv`), we prove `max_j_ulp <= 7` (in units of $2^{-200}$) across all 5633 nodes and all 2367 orders at $\log 8$.
- **Certified pole vector & tail bounds (`pole_vector_certified`, `tail_bounds_iv`):** Strictly positive series for $i_n(L/2)$ with geometric tail in `mp.iv`, and Robbins-bounded tail sums $\varepsilon_D, \varepsilon_B$ in `mp.iv`.
- **Bit-for-bit exact integer matrix multiplication & Cholesky verification (`exact_int_linalg.py`):**
  Every integer matrix is split into balanced 18-bit chunks $c \in [-2^{17}, 2^{17}]$. For inner dimension $K \le 2^{18}$, every chunk product dot-sum lies in $[-2^{52}, 2^{52}]$ and is represented **bit-for-bit exactly** in IEEE-754 `float64` BLAS `dgemm` (explicitly asserted integer-valued). Numba 24-bit-limb Cholesky produces the lower-triangular integer witness $\tilde{L}$, and the proof relies **solely** on the bit-for-bit exact integer residual $r = \|(\tilde{R}_N - \text{shift}\cdot I) - \tilde{L}\tilde{L}^T\|_\infty$, propagated with the exact entrywise enclosure bound $c_{\mathrm{err}} = N \Delta_{\mathrm{entry}} \ge \|R_N - \tilde{R}_N\|_2$.

---

## 3. Certified Continuum Positivity Results (Support $1.6$, $\log 8$, and $\log 9$)

### Theorem 1 (Audited Continuum Positivity at Total Support Length $\log 8$)
**Statement.** *For every complex-valued function $f \in L^2(-\tfrac12\log 8, \tfrac12\log 8)$ (total support length $2L = \log 8 = 2.07944154168\dots$, prime comb $n \in \{2, 3, 4, 5, 7\}$, $A_L = 5.852468364\dots$),*
$$Q(f, f) \ge 3.5482566 \times 10^{-33}\, \|f\|_2^2.$$
*Specifically, on real even functions $Q(f) \ge 3.5482566 \times 10^{-33}\|f\|_2^2$, and on real odd functions $Q(f) \ge 9.7615757 \times 10^{-30}\|f\|_2^2$.*

**Proof summary.** By Zhu §7 interval subdivision (`certify_symbol_tail_iv`), $\Psi_L(t) \ge \beta^* = 0.2$ is certified on $[1560, 2674]$ across 2244 covering `mp.iv` intervals (minimum certified margin $+1.379 \times 10^{-4}$), and analytically on $[2674, \infty)$ via our Binet proof of Lemma 3.1 ($\log(2674/2\pi) - 1/2674 - A_L > 0.2$). On $[0, 1560]$, $K = 5633$ certified Gauss–Legendre nodes across 48 panels assemble $R_{1183}$ in both parities with $B = 200$ bits and `dps = 60`. All input errors, corrected quadrature errors ($e_Q = 8.465 \times 10^{-55}$), and fixed-point roundings propagate rigorously to $c_{\mathrm{err}} \le 1.956 \times 10^{-49}$. Shifted Cholesky succeeds at $0.99 \lambda_{\mathrm{est}}$ with exact integer residual $r \le 5.272 \times 10^{-58}$, and tail bounds $\varepsilon_D \le 1.198 \times 10^{-145}$, $\varepsilon_B \le 9.610 \times 10^{-68}$ complete the block lower bound $\kappa = \min(\lambda_0 - r, \beta^* - \varepsilon_D) - \varepsilon_B$. $\square$

### Theorem 2 (Exact Spline-Pencil Simplicity on $[0, \log 8]$)
**Statement.** *Let $h = (\log 2)/q$ and let $G, B \in \mathbb{R}^{n \times n}$ ($n = 3q - 3$) be the exact Toeplitz Weil and $L^2$ Gram matrices of the cubic B-spline translates $\psi_j(u) = M_4(u/h - (j+2))$ supported in $[0, \log 8]$. Then the smallest generalized eigenvalue $\lambda_1(G, B)$ is strictly positive and simple on both meshes $q = 15$ and $q = 20$:*

| Mesh | $n$ | Max $G$ width | Max $B$ width | $\lambda_1 \ge$ (Thm 1) | $\lambda_1 \le U_1$ (rigorous) | $\lambda_2 > s_2$ (rigorous) | Ratio $\lambda_2/\lambda_1 >$ | Complement $c_{\mathrm{err}}$ | Exact residual $r$ |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| $q=15$ | 42 | $2.43 \times 10^{-44}$ | $1.32 \times 10^{-82}$ | $3.548 \times 10^{-33}$ | $2.843073001 \times 10^{-12}$ | $4.689346683 \times 10^{-11}$ | $16.4939$ | $5.44 \times 10^{-43}$ | $1.87 \times 10^{-66}$ |
| $q=20$ | 57 | $1.81 \times 10^{-44}$ | $9.88 \times 10^{-83}$ | $3.548 \times 10^{-33}$ | $3.136133162 \times 10^{-13}$ | $5.740546302 \times 10^{-12}$ | $18.3045$ | $5.06 \times 10^{-43}$ | $2.69 \times 10^{-66}$ |

**Proof summary.** Exact rational B-spline autocorrelation pieces $M_8$ yield $B_{jk} = h M_8(|j-k|)$ and exact degree-7 polynomial integrands for $W_{\mathrm{arch}}$ on every knot interval $[kh, (k+1)h]$ (with $P_0(s) = s^2 Q_0(s)$ cancelling the $u=0$ pole of $K(u) = e^{-u/2}/(1-e^{-2u})$), enclosed via certified 72-point Gauss–Legendre and Trefethen ATAP Theorem 19.3 on $E_\rho$ ($\rho = 4$ on $k=0$, $\rho = 2$ on $k \ge 1$). For an explicit exact vector $v$, the `mp.iv` Rayleigh quotient gives $\lambda_1 \le U_1$. For an explicit $n \times (n-1)$ matrix $Z$ containing the $(n-1)\times(n-1)$ identity submatrix (hence $\operatorname{rank} Z = n-1$ identically), enclosing $M = Z^T(G - s_2 B)Z$ in `mp.iv` and certifying $M \succ 0$ via exact integer Cholesky + residual proves $\lambda_2(G, B) > s_2$ by the Courant–Fischer minimax theorem. $\square$

*Algebraic vs. numerical separation:* Theorem 2 establishes unconditionally that the exact finite quotient $\mathbb{C}^n/\ker(G - \lambda_1 B)$ has dimension $n-1$ and carries the unique rank-$(n-1)$ companion unitary $S[e_j] = [e_{j+1}]$ whose eigenphases are identically the Carathéodory–Fejér roots of the null polynomial. The agreement of its low base-band frequencies with Riemann zeta ordinates (Logs 25–27) remains a purely numerical observation, not a theorem derived from Theorem 2.

---

## 4. Main Task: Scaling Bottleneck, New Mollified High-Pass Prime Compression, and Exact Obstructions

### 4.1 Why Zhu's Reduction Fails to Scale — and What Happens at the Quadratic-Form Level
In Zhu's one-stroke reduction, the tail cutoff $T_1 = 2\pi e^{A_L}$ grows **doubly exponentially** in $L$ because $A_L = 2\sum_{n < e^{2L}} \Lambda(n)/\sqrt{n} \sim 4e^L$ is the optimal *pointwise* upper bound on $P_L(t)$ (by Kronecker's theorem).

In physical log-scale $u \in [-L, L]$, the prime quadratic form is $\langle P_L f, f\rangle$, where $P_L = \Pi_L \sum_{2 \le n < e^{2L}} \frac{\Lambda(n)}{\sqrt{n}}(T_{\log n} + T_{-\log n}) \Pi_L$. Two exact improvements appear at the quadratic-form level, followed by two sharp obstructions:

#### Proposition 4.1 (Unweighted Schur Bound and Exact Asymptotic Norm of $P_L$)
For every $L > 0$,
$$\|P_L\|_{L^2(-L, L) \to L^2(-L, L)} \le M_L^{\mathrm{Schur}} := \sup_{u \in [-L, L]} \Big(\psi_{1/2}(e^{L+u}) + \psi_{1/2}(e^{L-u})\Big), \qquad \psi_{1/2}(X) := \sum_{2 \le n < X} \frac{\Lambda(n)}{\sqrt{n}}.$$
In particular, $M_L^{\mathrm{Schur}} = \psi_{1/2}(e^{2L}) = \frac12 A_L$ whenever the supremum is attained at the boundary $u = \pm L$ (verified for all $X \in \{3, 4, 5, 7, 8, 9, 11, 16, 32, 64, 128\}$). Asymptotically as $L \to \infty$, since $K_{\mathrm{pole}}(u-v) = 2\cosh(\frac{u-v}{2}) = e^{|u-v|/2} + e^{-|u-v|/2}$ and the Prime Number Theorem smooth density of $P_L$ is $e^{|u-v|/2}$,
$$\|P_L\|_{L^2(-L, L)} = (1 + o(1))\, e^L = \left(\frac14 + o(1)\right) A_L,$$
attained asymptotically by the even pole vector $\cosh(u/2)/\|\cosh(\cdot/2)\|_{L^2(-L, L)}$.

Numerical verification (`scripts/scaling_positivity_analysis.py`, exact piecewise-constant Galerkin lower bounds on $M = 1200$–$1600$ cells):

| $X = e^{2L}$ | $e^L$ | $A_L$ | $M_L^{\mathrm{Schur}}$ | $\|P_L\|$ | $\|P_L\|/e^L$ | $\|P_L\|/A_L$ | $|\langle \phi_{\max}, \widehat{\cosh}\rangle|$ | Zhu $T_1 = 2\pi e^{A_L}$ | $T_{\mathrm{quad}} = 2\pi e^{\|P_L\|}$ |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 5 | 2.236 | 2.9420 | 1.4710 | 1.2190 | 0.545 | 0.414 | 0.7633 | $1.19 \times 10^2$ | $2.13 \times 10^1$ |
| 7 | 2.646 | 4.3815 | 2.1907 | 1.7755 | 0.671 | 0.405 | 0.9123 | $5.02 \times 10^2$ | $3.71 \times 10^1$ |
| 8 | 2.828 | 5.8525 | 2.9262 | 2.0572 | 0.727 | 0.352 | 0.9429 | $2.19 \times 10^3$ | $4.92 \times 10^1$ |
| 9 | 3.000 | 6.3426 | 3.1713 | 2.2849 | 0.762 | 0.360 | 0.9640 | $3.57 \times 10^3$ | $6.17 \times 10^1$ |
| 16 | 4.000 | 9.9438 | 4.9719 | 3.6381 | 0.910 | 0.366 | 0.9875 | $1.31 \times 10^5$ | $2.39 \times 10^2$ |
| 32 | 5.657 | 17.8740 | 8.9370 | 5.8052 | 1.026 | 0.325 | 0.9930 | $3.64 \times 10^8$ | $2.09 \times 10^3$ |
| 64 | 8.000 | 26.4977 | 13.2488 | 8.7090 | 1.089 | 0.329 | 0.9960 | $2.02 \times 10^{12}$ | $3.81 \times 10^4$ |
| 128 | 11.314 | 39.8994 | 19.9497 | 12.6367 | 1.117 | 0.317 | 0.9975 | $1.34 \times 10^{18}$ | $1.93 \times 10^6$ |

*(Note: $\|P_L\|/e^L$ approaches $1$ from above as $1 + 2L/e^L - O(1/e^L)$ because $2\int_{-L}^L \cosh^2(u/2)\,du = 2(\sinh L + L) \approx e^L + 2L$.)*

#### Why Naive Physical-Space Splitting Fails: Boundary-Jump Coupling Obstruction
One cannot simply split $L^2(-L, L) = V_N \oplus V_N^\perp$ (Legendre modes) and bound $\langle P_L f_1, f_1\rangle \le \|P_L\|\|f_1\|_2^2$ on $V_N^\perp$ without controlling the off-diagonal coupling $(I - \Pi_{V_N}) P_L \Pi_{V_N}$. Exact piecewise Gauss–Legendre projection (`scripts/test_physical_coupling_and_dips.py`) at $L = 0.8$ shows that although the near-null ground state $f_0$ vanishes rapidly at $\pm L$ ($|f_0(L)| \sim 10^{-8}$, $\|(I-\Pi_{V_{20}})P_L f_0\|_2 < 10^{-8}$), general modes $T_n(\pm L) \ne 0$ generate jump discontinuities in $P_L T_n$ at $x = \pm(L - \log p^k)$, yielding slow algebraic decay:
$$\|(I - \Pi_{V_N}) P_L T_0\|_2 \approx \frac{0.33}{\sqrt{N}} \qquad (0.0260 \text{ even at } N = 160).$$

---

### 4.2 New Continuum Inequality: Mollified High-Pass Prime Compression (Theorem 3) and Audited $\log 9$ Certificate (Theorem 4)

To exploit the physical-space prime-compression norm $M_{L, \delta} \le \frac12 A_L$ on the **entire form domain** $L^2(-L, L)$ with **zero** boundary-jump coupling, we introduce a compactly supported high-pass mollifier decomposition:

#### Theorem 3 (Mollified High-Pass Prime-Compression Continuum Reduction)
*Let $L > 0$, $\delta > 0$, and let $\psi \in L^1(\mathbb{R})$ be real, even, supported in $[-\delta/2, \delta/2]$, with $\int \psi = 1$. Let $L' = L + \delta/2$ and let $M_{L, \delta}$ be any upper bound on $\|P_L\|_{L^2(-L', L') \to L^2(-L', L')}$ (for instance, the unweighted Schur bound $M_{L,\delta}^{\mathrm{Schur}} = \sup_{u \in [-L', L']} (\psi_{1/2}(e^{L'+u}; <e^{2L}) + \psi_{1/2}(e^{L'-u}; <e^{2L}))$). Then for **every** $f \in L^2(-L, L)$,*
$$Q(f, f) \ge \widetilde{Q}_{L, \delta}(f) := \pm 2(\mathrm{pole})^2 + \frac{1}{2\pi}\int_{\mathbb{R}} \widetilde{\Psi}_{L, \delta}(t)\,|\widehat{f}(t)|^2\,dt,$$
*where*
$$\widetilde{\Psi}_{L, \delta}(t) := \Omega(t) - \big(2\widehat{\psi}(t) - \widehat{\psi}(t)^2\big) P_L(t) - M_{L, \delta}\big(1 - \widehat{\psi}(t)\big)^2.$$
*Moreover, choosing the Kaiser–sinc mollifier $\psi(u) = Z_0^{-1}\frac{\sin(f_c u)}{\pi u} I_0\big(\beta_k\sqrt{1-(2u/\delta)^2}\big)\mathbf{1}_{|u|\le\delta/2}$ with parameters satisfying $T^\sharp > f_c + \frac{2\beta_k}{\delta}$, we have the exact closed-form analytic bound for **all** $t \in [T^\sharp, \infty)$:*
$$|\widehat{\psi}(t)| \le \varepsilon_{\mathrm{stop}} := \frac{f_c\,\delta}{\pi Z_0 \sqrt{(\delta(T^\sharp - f_c)/2)^2 - \beta_k^2}},$$
*and consequently, for **every** $t \ge T^\sharp \ge 15/4$,*
$$\widetilde{\Psi}_{L, \delta}(t) \ge \beta^* := \log\!\left(\frac{T^\sharp}{2\pi}\right) - \frac{1}{T^\sharp} - M_{L, \delta}(1 + \varepsilon_{\mathrm{stop}})^2 - (2\varepsilon_{\mathrm{stop}} + \varepsilon_{\mathrm{stop}}^2) A_L.$$

**Proof.** Set $g := f - \psi * f$. Since $\operatorname{supp}(f) \subseteq [-L, L]$ and $\operatorname{supp}(\psi) \subseteq [-\delta/2, \delta/2]$, we have $\operatorname{supp}(g) \subseteq [-L', L']$ and $\widehat{g}(t) = (1 - \widehat{\psi}(t))\widehat{f}(t)$. Therefore,
$$\frac{1}{2\pi}\int_{\mathbb{R}} (1 - \widehat{\psi}(t))^2 P_L(t) |\widehat{f}(t)|^2\,dt = \langle P_L g, g\rangle_{L^2(-L', L')} \le M_{L, \delta}\|g\|_2^2 = \frac{1}{2\pi}\int_{\mathbb{R}} M_{L, \delta}(1 - \widehat{\psi}(t))^2 |\widehat{f}(t)|^2\,dt.$$
Writing $P_L(t) = (1 - (1-\widehat{\psi}(t))^2) P_L(t) + (1-\widehat{\psi}(t))^2 P_L(t)$ immediately yields $Q(f, f) \ge \widetilde{Q}_{L, \delta}(f)$. For the Kaiser–sinc tail, Parseval's identity and the exact Fourier transform $\widehat{k_{\beta_k,\delta}}(s) = \delta \sinh(\sqrt{\beta_k^2 - (\delta s/2)^2})/\sqrt{\beta_k^2 - (\delta s/2)^2}$ give
$$\widehat{\psi}(t) = \frac{\delta}{2\pi Z_0}\int_{t - f_c}^{t + f_c} \frac{\sinh(\sqrt{\beta_k^2 - (\delta s/2)^2})}{\sqrt{\beta_k^2 - (\delta s/2)^2}}\,ds.$$
For every $t \ge T^\sharp > f_c + 2\beta_k/\delta$ and every $s \in [t - f_c, t + f_c]$, we have $\delta s/2 \ge \delta(T^\sharp - f_c)/2 > \beta_k$, so the numerator becomes $i\sin(\sqrt{(\delta s/2)^2 - \beta_k^2})$ of modulus $\le 1$, proving $|\widehat{\psi}(t)| \le \varepsilon_{\mathrm{stop}}$ uniformly on $[T^\sharp, \infty)$. Combining with our Binet proof of Lemma 3.1 yields $\widetilde{\Psi}_{L, \delta}(t) \ge \beta^*$ for all $t \ge T^\sharp$. $\square$

#### Quantitative Impact on Cutoffs and Matrix Dimensions
Theorem 3 breaks through Zhu's pointwise threshold $T_1 = 2\pi e^{A_L}$ (and Zhu §7's last-dip cutoff) at every tested window:
- **$\log 7$** (numerical test, `test_mollified_fast.py`): positive definite at $T^\sharp = 420, N = 320$ ($\lambda_{\min} = 4.621 \times 10^{-28}$, vs Zhu $T_1 = 502.4$, Zhu §7 dip $480.5$, Log 28 $T^\sharp = 800, N = 609$).
- **$\log 8$** (numerical test, `test_mollified_fast.py`): positive definite at $T^\sharp = 620, N = 490$ ($\lambda_{\min} = 3.300 \times 10^{-33}$ in $97.6\text{ s}$, vs Zhu $T_1 = 2187.1$, Zhu §7 $T^\sharp = 1560, N = 1183$, Log 28 $T^\sharp = 3000, N = 2199$ — a **$4.5\times$** reduction in dimension and **$90\times$** reduction in Cholesky cost).
- **$\log 9$** (fully audited rigorous certificate, Theorem 4 below): certified at $T^\sharp = 720, N = 620$ ($5\times$ below Zhu $T_1 = 3570.5$ and $4.3\times$ below Zhu §7's last dip $t = 3100$).

#### Theorem 4 (Audited Continuum Positivity at Total Support Length $\log 9$)
**Statement.** *For every complex-valued function $f \in L^2(-\tfrac12\log 9, \tfrac12\log 9)$ (total support length $2L = \log 9 = 2.19722457734\dots$, prime comb $n \in \{2, 3, 4, 5, 7, 8\}$, $A_L = 6.342597436\dots$),*
$$Q(f, f) \ge 1.9722215 \times 10^{-38}\, \|f\|_2^2.$$
*Specifically, on real even functions $Q(f) \ge 1.9722215 \times 10^{-38}\|f\|_2^2$, and on real odd functions $Q(f) \ge 7.7242699 \times 10^{-35}\|f\|_2^2$.*

**Certified Summary Table (All Three Audited Continuum Windows):**

| Window ($2L$) | Method | $T^\sharp$ | Zhu $T_1$ | $\beta^*$ | $N$ | Sector | $\lambda_{\min}$ upper bound | Certified $\kappa$ | $c_{\mathrm{err}}$ | Exact $r$ | $\varepsilon_D$ | $\varepsilon_B$ |
|---|---|---:|---:|---:|---:|---|---:|---:|---:|---:|---:|---:|
| $1.6$ ($L=0.8$) | Audited Zhu | 200 | 119.0 | 0.5135 | 200 | even | $1.0276896 \times 10^{-17}$ | $1.0174127 \times 10^{-17}$ | $4.17 \times 10^{-46}$ | $6.28 \times 10^{-53}$ | $1.85 \times 10^{-212}$ | $1.76 \times 10^{-102}$ |
| $1.6$ ($L=0.8$) | Audited Zhu | 200 | 119.0 | 0.5135 | 200 | odd | $1.1410526 \times 10^{-14}$ | $1.1296421 \times 10^{-14}$ | $4.19 \times 10^{-46}$ | $6.70 \times 10^{-53}$ | $7.36 \times 10^{-214}$ | $3.51 \times 10^{-103}$ |
| $\log 8$ ($2.0794$) | Audited Zhu §7 | 1560 | 2187.1 | 0.2000 | 1183 | even | $3.5840975 \times 10^{-33}$ | $3.5482566 \times 10^{-33}$ | $1.96 \times 10^{-49}$ | $5.27 \times 10^{-58}$ | $1.20 \times 10^{-145}$ | $9.61 \times 10^{-68}$ |
| $\log 8$ ($2.0794$) | Audited Zhu §7 | 1560 | 2187.1 | 0.2000 | 1183 | odd | $9.8601774 \times 10^{-30}$ | $9.7615757 \times 10^{-30}$ | $1.96 \times 10^{-49}$ | $5.27 \times 10^{-58}$ | $1.41 \times 10^{-146}$ | $3.29 \times 10^{-68}$ |
| $\log 9$ ($2.1972$) | **Theorem 3** | **720** | 3570.5 | 1.5687 | **620** | even | $1.9921430 \times 10^{-38}$ | **$1.9722215 \times 10^{-38}$** | $2.70 \times 10^{-55}$ | $2.49 \times 10^{-64}$ | $4.84 \times 10^{-151}$ | $2.35 \times 10^{-69}$ |
| $\log 9$ ($2.1972$) | **Theorem 3** | **720** | 3570.5 | 1.5687 | **620** | odd | $7.8022929 \times 10^{-35}$ | **$7.7242699 \times 10^{-35}$** | $2.71 \times 10^{-55}$ | $2.49 \times 10^{-64}$ | $4.92 \times 10^{-152}$ | $7.48 \times 10^{-70}$ |

*(For $\log 9$, Theorem 3 used $\delta = 0.4$, $f_c = 370$, $\beta_k = 64$, $M_{L,\delta}^{\mathrm{Schur}} = 3.1712987 = A_L/2$, analytic stopband $\varepsilon_{\mathrm{stop}} = 5.333 \times 10^{-27}$ for all $t \ge 720$, Kaiser quadrature bound $\varepsilon_{\psi,q} = 1.424 \times 10^{-79}$, $\|\psi\|_1 \le 47.11$, $K = 5199$ nodes on 46 panels, $e_Q = 6.877 \times 10^{-62}$, `bits = 220`, `dps = 72`. The odd/even ratio $3916.5$ matches Zhu's empirical law $10^{2.07 L + 1.32} \approx 3927$.)*

---

### 4.3 Narrowed Tail Obstruction: High-Frequency Kronecker Wavepackets (Theorem 5)
Does a frequency-independent high-pass constant $C_L$ in Theorem 3 (or any variant bounding $\langle P_L f, f\rangle \le C_L\|f\|_2^2$ uniformly on the entire tail $|t| > T$) yield a sub-doubly-exponential cutoff as $L \to \infty$? **No — Theorem 5 rules out any frequency-independent improvement below $\|P_L\|_{L^2(-L, L)}$, while leaving open frequency-dependent control in the intermediate band $[T^\sharp, 2\pi e^{\|P_L\|}]$.**

#### Theorem 5 (Kronecker Wavepacket Floor for Frequency-Independent High-Pass Constants)
*Fix any $L > 0$, any frequency cutoff $T > 0$, and any $\varepsilon > 0$. There exists $f \in C_c^\infty(-L, L)$ with $\int_{|t| \le T} |\widehat{f}(t)|^2\,dt < \varepsilon \|f\|_2^2$ (hence $f$ is arbitrarily concentrated in the high-frequency tail $|t| > T$ and satisfies $|K_{\mathrm{pole}}(f, f)| < \varepsilon \|f\|_2^2$) such that*
$$\frac{\langle P_L f, f\rangle}{\|f\|_2^2} \ge \|P_L\|_{L^2(-L, L)} - \varepsilon.$$
*Consequently, **no frequency-independent constant** $C_L < \|P_L\|_{L^2(-L, L)} = (1 + o(1))e^L$ can bound $\langle P_L f, f\rangle / \|f\|_2^2$ uniformly over high-pass functions supported in $[-L, L]$, so any scheme that replaces $P_L$ by a single constant on the entire tail $|t| > T^\sharp$ must have $T^\sharp \ge 2\pi\exp((1 + o(1))e^L)$.*

*Scope caveat (important narrowing).* Kronecker recurrence produces arbitrarily **late** returns $t_k \to \infty$, where $\Omega(t_k) \sim \log(t_k/2\pi)$ already dominates $\|P_L\|$. Theorem 5 therefore does **not** prove that every valid cutoff for the full Weil form must be doubly exponential: achieving a smaller cutoff $T^\sharp \ll 2\pi e^{\|P_L\|}$ only requires controlling $P_L(t)$ (or the bandwidth-localized modulated prime form) against $\Omega(t)$ at the *same* $t$ inside the intermediate band $[T^\sharp, 2\pi e^{\|P_L\|}]$ (see Log 30).

**Proof.** Choose $\phi \in C_c^\infty(-L, L)$ with $\|\phi\|_2 = 1$ and $\langle P_L \phi, \phi\rangle \ge \|P_L\|_{L^2(-L,L)} - \varepsilon/2$. Because $\{\log p : p < e^{2L}\}$ are $\mathbb{Q}$-linearly independent, Kronecker's theorem supplies arbitrarily large frequencies $t_k \to \infty$ with $\max_{n < e^{2L}} |e^{i t_k \log n} - 1| < \varepsilon / (2 A_L)$. Setting $f_k(u) = e^{i t_k u}\phi(u) \in C_c^\infty(-L, L)$ gives $\widehat{f_k}(t) = \widehat{\phi}(t - t_k)$ (so the low-frequency mass on $[-T, T]$ and the smooth rank-2 pole pairing $K_{\mathrm{pole}}(f_k, f_k)$ both vanish as $O(t_k^{-2})$), while
$$\langle P_L f_k, f_k\rangle = \sum_{n < e^{2L}} \frac{\Lambda(n)}{\sqrt{n}} \cdot 2\operatorname{Re}\!\left(e^{-i t_k \log n}\langle T_{\log n}\phi, \phi\rangle\right) \ge \langle P_L \phi, \phi\rangle - \frac{\varepsilon}{2} \ge \|P_L\|_{L^2(-L, L)} - \varepsilon. \quad \square$$

**Quantitative check and finite-basis trap exposed (`scaling_positivity_analysis.py`):**
1. On a finite grid of $M = 1200$ cells, the norm of $P_L$ restricted to the pole-orthogonal complement $\{\cosh(u/2), \sinh(u/2)\}^\perp$ appeared to grow only linearly as $2L$ ($1.970 \to 2.869 \to 3.413 \to 4.043 \to 4.755$ for $X = 8 \to 128$). **This is a finite-basis artifact:** the grid Nyquist frequency $\pi/h$ lies below the Kronecker resonances for $X \ge 16$.
2. On the true continuum domain at $2L = \log 8$, evaluating $f(u) = e^{i t_0 u}\phi_{\max}(u)$ at $t_0 = 3099.90$ (above the grid Nyquist $1812$) gives $\langle P_L f, f\rangle / \|f\|_2^2 = 2.0122$ ($97.8\%$ of $\|P_L\| = 2.0572$) while $K_{\mathrm{pole}}(f, f) = 3.383 \times 10^{-4}$ (virtually orthogonal to the pole subspace).
3. **What is missing to break doubly exponential scaling:** Although Kronecker resonances exist as $t \to \infty$, Dirichlet's box principle places simultaneous alignment of $\pi(e^{2L})$ primes at $t \sim \exp(\Theta(e^{2L}/L)) \gg 2\pi \exp(e^L)$. Bounding $P_L(t)$ strictly below $\Omega(t)$ on the intermediate range $t \in [T^\sharp, 2\pi \exp(e^L)]$ without checking every point requires **arithmetic cancellation** in $\sum_{n < e^{2L}} \frac{\Lambda(n)}{\sqrt{n}} n^{-it}$ — which directly meets the classical zero-free region / Perron-formula barrier for $-\zeta'/\zeta(\frac12 + it)$.

---

## 5. Arithmetic Factorization Obstruction and Passage to the Global Operator

### 5.1 Narrowed Obstruction to Local / Fourier-Multiplier Factorizations
By the exact identity $2\cosh(\frac{u-v}{2}) = e^{|u-v|/2} + e^{-|u-v|/2}$, the geometric Weil form decomposes on $L^2(-L, L)$ as
$$Q(f, f) = \frac{1}{2\pi}\int_{\mathbb{R}} |\widehat{f}(t)|^2 \left(\Omega(t) + \frac{1}{\frac14 + t^2}\right) dt + \int_0^{2L} 2\operatorname{Re}(f*\widetilde{f})(u)\,d\!\left(2e^{u/2} - 2 - \psi_{1/2}(e^u)\right).$$
Comparing against the adelic return controls (Logs 16, 19–24):
- Local $p$-adic Bruhat–Schwartz dilation traces (Log 19) recover the exact prime-power weights $(\log p) p^{-|r|/2}$ (with the graded $(1 - p^{-r})$ factor supplying the minus sign) and exclude the spurious $\log(pq)$ cross-term of tensor gluing.
- However, Connes' renormalized cutoff trace on $X_S$ (Logs 16, 23) yields an **absorption identity** $\operatorname{Tr}_\Lambda = 2g(0)\log(\Lambda/\sqrt{2\pi}) + h(\pm i/2) - \sum_\rho h(\gamma_\rho)$ (opposite sign to Weil emission).
- **Exact scope of the symbol-sign obstruction:** Any positive quadratic form $T(f, g) = \langle Jf, Jg\rangle$ realized as a **positive Fourier multiplier** (or as an additive sum $\sum_v \langle J_v f, J_v g\rangle$ of translation-invariant Fourier-multiplier / pointwise-symbol forms on $\mathbb{R}$) has a pointwise nonnegative Fourier symbol $\sigma(t) \ge 0$ a.e. Since $\Psi_L(t) = \Omega(t) - P_L(t)$ is strictly negative near $t = 0$ ($\Omega(0) = -5.372$) and near finite prime resonances (e.g., $t = 1550.15$ on $\log 8$), no positive Fourier-multiplier realization of $\Psi_L$ exists, and the specific additive Sonin compressions tested in Logs 19–24 fail for the same reason.
- **What is NOT ruled out:** A negative pointwise symbol does **not** by itself rule out **nonlocal** positive factorizations $Q(f, g) = \langle Jf, Jg\rangle$ (nor sums of nonlocal positive maps) that encode the pole–prime–archimedean cancellation across support $[-L, L]$ without acting as pointwise multipliers in frequency. Any general no-go theorem would require an explicit locality hypothesis on the $J_v$.

### 5.2 Theorem 6 (Conditional Exhaustion-to-Operator Passage and Multiplicity Accounting)
**Hypotheses (Unproved Global Input).** Suppose there exists a sequence $L_j \to \infty$ and $\eta_j \to 0$ ($\eta_j \ge 0$) such that for every $j$ and every $f \in C_c^\infty(-L_j/2, L_j/2)$, $Q(f, f) \ge -\eta_j \|f\|_2^2$.

**Conclusions (Proved unconditionally from the hypothesis above, without RH as input):**
1. *Global nonnegativity:* For every fixed $f \in C_c^\infty(\mathbb{R})$, $\operatorname{supp}(f) \subseteq [-L_j/2, L_j/2]$ for all large $j$; taking $j \to \infty$ gives $Q(f, f) \ge 0$. Because every window uses the same fixed form $Q$, no gluing of finite extremal measures or spline unitaries is required.
2. *Hilbert space and unitary dilation group:* Let $\mathcal{N} = \{f \in C_c^\infty(\mathbb{R}) : Q(f, f) = 0\}$ (a linear subspace by Cauchy–Schwarz) and let $\mathcal{H}_Q$ be the completion of $C_c^\infty(\mathbb{R})/\mathcal{N}$ under $\langle [f], [g]\rangle_Q = Q(f, g)$. Translation invariance $Q(T_t f, T_t g) = Q(f, g)$ descends to a unitary one-parameter group $U_t[f] = [T_t f]$ on $\mathcal{H}_Q$. On any fixed compact window $[-R, R]$, the proved Gårding upper bound $Q(\phi, \phi) \le C_{R+1}\|\phi\|_{H^{\log}}^2 \le C'_{R+1}\|\phi\|_{H^1}^2$ gives $\|U_t[f] - [f]\|_Q \to 0$ as $t \to 0$, so $t \mapsto U_t$ is strongly continuous on $\mathcal{H}_Q$.
3. *Self-adjoint generator:* By Stone's theorem, $U_t = e^{-itH}$ for a unique self-adjoint operator $H$ on $\mathcal{H}_Q$ with core $C_c^\infty(\mathbb{R})/\mathcal{N}$, on which $H[f] = [-i\partial_u f]$.
4. *Spectral reality and full spectral identity:* By the Bochner–Schwartz theorem, $W$ is the inverse Fourier transform of a unique nonnegative tempered Radon measure $\mu$ on $\mathbb{R}$, so $Q(f, g) = \int_{\mathbb{R}} \widehat{f}(s)\overline{\widehat{g}(s)}\,d\mu(s)$. Equating this to the unconditional Weil explicit formula (with complex parameter $s_\rho = (\rho - \frac12)/i$, including both the archimedean and pole terms) on all Paley–Wiener test functions $f * \widetilde{g}$ forces every nontrivial zero $\rho$ to satisfy $s_\rho \in \mathbb{R}$ (i.e. $\operatorname{Re}\rho = \frac12$) and uniquely identifies $\mu = \sum_{\gamma\text{ distinct}} m_\gamma \delta_\gamma$. By Cauchy–Schwarz, polynomial zero-counting growth $N(T) = O(T\log T)$, and Fourier uniqueness for tempered distributions, $[f] \mapsto \widehat{f}$ extends to a unitary equivalence $\Phi: \mathcal{H}_Q \xrightarrow{\sim} L^2(\mathbb{R}, \mu)$, under which
   $$(\Phi H \Phi^{-1} v)(s) = s\,v(s), \qquad \operatorname{Dom}(H) = \left\{v \in L^2(\mu) : \int_{\mathbb{R}} s^2 |v(s)|^2\,d\mu(s) < \infty\right\}.$$
5. *Multiplicity accounting (explicit distinction):*
   - **Distinct ordinates:** $\sigma(H) = \operatorname{supp}(\mu)$ equals the set of distinct nontrivial zero ordinates $\{\gamma\}$.
   - **Zero multiplicities as spectral weights, NOT eigenspace dimensions:** Every eigenvalue $\gamma \in \sigma(H)$ is **simple** in scalar $L^2(\mu)$ ($\dim\ker(H - \gamma) = 1$, spanned by $\mathbf{1}_{\{\gamma\}}$). The zero multiplicity $m_\gamma$ appears solely as the atom weight $\mu(\{\gamma\}) = m_\gamma$ in the weighted spectral pairing $Q(f, g) = \int \widehat{f}\overline{\widehat{g}}\,d\mu$. Thus the ordinary operator trace $\operatorname{Tr}(h(H)) = \sum_{\text{distinct }\gamma} h(\gamma)$ matches the multiplicity-weighted explicit formula **only** if all zeros are simple or if a multiplicity-sensitive vector-valued lift $\bigoplus_\gamma \mathbb{C}^{m_\gamma}$ is supplied independently.

---

## 6. Master Ledger

| Category | Item | Status / Quantitative Result | Source / Verification |
|---|---|---|---|
| **Continuum Theorem (Unconditional)** | Audited Weil positivity on support $1.6$ ($L=0.8$) | $Q(f) \ge 1.0174127 \times 10^{-17}\|f\|_2^2$ (complex $f$; odd: $1.130 \times 10^{-14}$) | `certified_window_positivity.py`, `data/certified_window_positivity.json` |
| **Continuum Theorem (Unconditional)** | Audited Weil positivity on support $\log 8 = 2.0794$ | $Q(f) \ge 3.5482566 \times 10^{-33}\|f\|_2^2$ (complex $f$; odd: $9.762 \times 10^{-30}$) | `certified_window_positivity.py`, `data/certified_window_positivity.json` |
| **Continuum Theorem (Unconditional)** | Mollified high-pass prime-compression reduction (Theorem 3) | Replaces $A_L$ by $M_{L,\delta}^{\mathrm{Schur}} \le A_L/2$ on all of $L^2(-L, L)$ with closed-form Kaiser–sinc tail on $[T^\sharp, \infty)$ | Section 4.2, `certified_mollified_log9.py` |
| **Continuum Theorem (Unconditional)** | Audited Weil positivity on support $\log 9 = 2.1972$ (Theorem 4) | $Q(f) \ge 1.9722215 \times 10^{-38}\|f\|_2^2$ (complex $f$; odd: $7.724 \times 10^{-35}$) at $T^\sharp = 720, N = 620$ ($5\times$ below Zhu $T_1$) | `certified_mollified_log9.py`, `data/certified_mollified_log9.json` |
| **Continuum Theorem (Unconditional)** | Self-contained Binet proof of Zhu Lemma 3.1 & zero-wrapping Bessel ball bound | $\operatorname{Re}\psi(\tfrac14+\tfrac{it}{2}) - \log\pi \ge \log\tfrac{t}{2\pi} - \tfrac{1}{t}$ ($t \ge \tfrac{15}{4}$); exact Lyapunov contraction kills oscillatory wrapping | Section 2.2, `rigorous_building_blocks.py` |
| **Continuum Theorem (Unconditional)** | Narrowed Kronecker wavepacket obstruction (Theorem 5) | No **frequency-independent** tail constant $C_L < \|P_L\|_{L^2(-L,L)} \sim e^L$ bounds $\langle P_L f, f\rangle/\|f\|_2^2$ on $|t|>T$; does not rule out frequency-dependent intermediate-band control (Log 30) | Section 4.3, `scaling_positivity_analysis.py` |
| **Continuum Theorem (Conditional)** | Exhaustion-to-operator passage (Theorem 6) | $Q|_{[-L_j,L_j]} \ge -\eta_j\|\cdot\|_2^2$ ($\eta_j \to 0$) $\implies$ RH, global self-adjoint $H$ on $\mathcal{H}_Q \cong L^2(\sum m_\gamma \delta_\gamma)$ (simple eigenvalues, multiplicities as weights) | Section 5.2 |
| **Exact Finite-Algebra Result** | Exact spline-pencil simplicity on $[0, \log 8]$ (Theorem 2) | $\lambda_2/\lambda_1 > 16.4939$ ($q=15, n=42$) and $> 18.3045$ ($q=20, n=57$) on exact $(G, B)$; rank-$(n-1)$ shift unitary unconditionally well defined | `certified_spline_simplicity.py`, `data/certified_spline_simplicity.json` |
| **Exact Finite-Algebra Result** | Exact integer Cholesky & chunked BLAS residual | Bit-for-bit exact 18-bit chunked `dgemm` residuals $r \le 5.27 \times 10^{-58}$ ($\log 8$) and $r \le 2.49 \times 10^{-64}$ ($\log 9$) | `exact_int_linalg.py` |
| **Numerical Observation** | Mollified reduction at $\log 7$ & $\log 8$ | Positive definite at $T^\sharp = 420, N = 320$ ($\log 7$) and $T^\sharp = 620, N = 490$ ($\log 8$, $97.6\text{ s}$) | `test_mollified_fast.py`, `data/mollified_prime_bound_tests.json` |
| **Numerical Observation** | Exact prime-operator spectral alignment | $\|P_L\|/e^L = 1.117$, $|\langle\phi_{\max}, \widehat{\cosh}\rangle| = 0.9975$ at $X = 128$; Kronecker packet at $t_0 = 3099.90$ achieves $97.8\%$ of $\|P_L\|$ | `scaling_positivity_analysis.py`, `data/scaling_positivity_analysis.json` |
| **Numerical Observation** | Physical-space boundary-jump coupling | $\|(I-\Pi_{V_N})P_L T_0\|_2 \approx 0.33/\sqrt{N}$ (blocks naive Legendre splitting), whereas ground state vanishes at $\pm L$ ($|f_0(L)| \sim 10^{-8}$) | `test_physical_coupling_and_dips.py`, `data/physical_coupling_diagnostic.json` |
| **Open Problem / Conjecture** | Unconditional exhaustion $Q|_{[-L_j,L_j]} \ge -\eta_j\|\cdot\|_2^2$ ($L_j \to \infty$) | **OPEN** (equivalent to RH). Missing lemma: an unconditional bound controlling the prime-sum cancellation $\sum_{n < e^{2L}} \frac{\Lambda(n)}{\sqrt{n}}\cos(t\log n) < \Omega(t)$ on the intermediate range $t \in [T^\sharp, 2\pi\exp(e^L)]$ (or a global non-local arithmetic cokernel factorization $Q = \langle J\cdot, J\cdot\rangle$) | Sections 4.3 & 5.1 |

---

## 7. Next Test That Could Push the Boundary Further

1. **Immediate stress-test of Theorem 3 past Zhu's retracted $2.38$ ($\log 11 = 2.3979$):**
   At $2L = \log 11$ (comb $n \in \{2,3,4,5,7,8,9\}$, $A_L = 7.0750$, Zhu $T_1 = 7427.0$, Zhu §7 last dip $5548$), the unweighted Schur bound $M_{L, \delta}^{\mathrm{Schur}}$ with $\delta = 0.35$ is $\approx 3.54$ ($T_{\mathrm{Schur}} \approx 216$), so Theorem 3 predicts a cutoff $T^\sharp \approx 900$–$1000$ ($N \approx 900$–$1000$, margin $\lambda_{\min} \sim 10^{-48}$, $B = 260$ bits) — **7.5$\times$ smaller than Zhu's $T_1$** and directly crossing Zhu's retracted $2.38$ threshold.
2. **To attack the global scaling barrier (not just one more window):**
   Any mechanism capable of breaking doubly exponential $T^\sharp \sim 2\pi\exp(e^L)$ must inject **explicit prime-cancellation / zero-free-region estimates** (e.g., Vinogradov–Korobov or explicit Perron/zero-density bounds on $\sup_{T^\sharp \le t \le 2\pi\exp(e^L)} P_L(t)$) into the symbol tail, OR construct a non-local global arithmetic factorization $Q(f, g) = \langle Jf, Jg\rangle$ on an adelic cokernel that simultaneously couples the rank-2 pole, prime shifts, and archimedean kernel without passing through pointwise frequency positivity.

---

## 8. Reproducibility Commands

All results in this log reproduce directly inside `c:\Users\Lenovo\Downloads\hilbert-polya`:

```powershell
# 1. Unit self-test of rigorous mp.iv building blocks
python scripts/rigorous_building_blocks.py

# 2. Audited continuum control at support 1.6 (even & odd)
python scripts/certified_window_positivity.py --L 0.8 --T 200 --N 200 --parity both --dps 60 --bits 180 --workers 4 --hmax 15 --key control_1.6

# 3. Audited continuum positivity at total support length log 8 (even & odd)
python scripts/certified_window_positivity.py --X 8 --T 1560 --beta 0.2 --parity both --dps 60 --bits 200 --workers 4 --hmax 25 --key audited_log8_T1560

# 4. Exact spline-pencil simplicity on [0, log 8] (q=15, n=42 and q=20, n=57)
python scripts/certified_spline_simplicity.py

# 5. Scaling bottleneck, Kronecker wavepacket obstruction, and physical-space coupling diagnostics
python scripts/scaling_positivity_analysis.py
python scripts/test_physical_coupling_and_dips.py
python scripts/test_mollified_fast.py

# 6. Audited continuum positivity at total support length log 9 via Theorem 3 (even & odd)
python scripts/certified_mollified_log9.py --X 9 --delta 0.4 --fc 370 --beta_k 64 --T 720 --N 620 --n_u 280 --dps 72 --bits 220 --workers 4 --hmax 12
```
