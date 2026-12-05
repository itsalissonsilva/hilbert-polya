# Research Log 30: Audited Continuum Positivity at $\log 11$, Narrowed Obstructions, and Intermediate-Band Prime-Phase Alignment

**Date:** 2026-12-02  
**Workspace:** `c:\Users\Lenovo\Downloads\hilbert-polya`  
**Follow-up to:** [Log 29](29_audited_log8_log9_mollified_positivity_and_scaling_obstructions.md)  
**Primary Artifacts:**
- Audited $\log 11$ continuum certificate: [certified_mollified_log11.json](../data/certified_mollified_log11.json) via [certified_mollified_log9.py](../scripts/certified_mollified_log9.py)
- Intermediate-band alignment scan & analytic crossovers: [intermediate_band_alignment.json](../data/intermediate_band_alignment.json) via [intermediate_band_alignment.py](../scripts/intermediate_band_alignment.py)
- Bandwidth-localized modulated prime norm: [sandwiched_band_norm.json](../data/sandwiched_band_norm.json) via [verify_sandwiched_band_norm.py](../scripts/verify_sandwiched_band_norm.py)
- Regularized Gabor band compression test: [gabor_band_compression.json](../data/gabor_band_compression.json) via [test_gabor_band_compression.py](../scripts/test_gabor_band_compression.py)

---

## Executive Summary

1. **Narrowed Obstructions (Applied to Log 29 and Formalized Below):**
   - **Theorem 5 (Kronecker wavepackets)** is narrowed to what the proof actually establishes: Kronecker recurrence rules out any **frequency-independent** high-pass constant $C_L < \|P_L\|_{L^2(-L, L)}$ valid on the entire tail $|t| > T$. Because Kronecker returns occur arbitrarily *late* (where $\Omega(t) \sim \log(t/2\pi)$ already dominates $\|P_L\|$), Theorem 5 does **not** prove that every valid cutoff for the full Weil form must be doubly exponential; a smaller cutoff only requires comparing the localized prime form against $\Omega(t)$ at the *same* $t$ in the intermediate band $[T_0, 2\pi e^{\|P_L\|}]$.
   - **Factorization obstruction (Log 29 §5.1)** is narrowed to match its proof: a negative pointwise symbol $\Psi_L(t) = \Omega(t) - P_L(t)$ rules out positive **Fourier-multiplier / pointwise-symbol** realizations (and explains why the additive Sonin compressions of Logs 19–24 fail), but does **not** by itself rule out **nonlocal** positive factorizations $Q(f, g) = \langle Jf, Jg\rangle$ without an explicit locality hypothesis on the $J_v$.
2. **Unconditional Continuum Theorem Beyond Zhu's Withdrawn $2.38$ (Theorem 7):**
   Using the Theorem 3 mollified high-pass prime-compression reduction (Kaiser–sinc $\delta = 0.45$, $f_c = 455$, $\beta_k = 86$, composite 6-panel even quadrature) with zero floating-point allowances, we prove unconditionally that for **every complex-valued** $f \in L^2(-\frac12\log 11, \frac12\log 11)$ (total support length $2L = \log 11 = 2.3978952728\dots > 2.38$):
   $$Q(f, f) \ge 6.2961989 \times 10^{-49}\, \|f\|_2^2 \qquad (\text{even: } 6.2961989 \times 10^{-49},\quad \text{odd: } 3.6938320 \times 10^{-45}).$$
   This is certified at cutoff $T^\sharp = 880$ and $N = 810$ modes per parity — **$8.44\times$ below Zhu's pointwise threshold** $T_1 = 7427.04$ and **$6.3\times$ below Zhu §7's last pointwise dip** ($t \approx 5548$) — with operator-norm enclosure error $c_{\mathrm{err}} \le 2.48 \times 10^{-61}$ and bit-for-bit exact integer Cholesky residual $r \le 2.91 \times 10^{-76}$ ($27$ orders of magnitude below $\kappa$).
3. **Intermediate-Band Prime-Phase Alignment & Regularized Gabor Compression (Theorem 8):**
   Attacking the sharper global question — controlling prime-phase near-alignment in the intermediate band where $\Omega(t) < \|P_L\|_{L^2(-L, L)}$ — yields three concrete results:
   - **Bandwidth-localized suppression is real:** While pointwise peaks satisfy $P_L(t) > \Omega(t)$ up to $t = 1178.65$ ($X = 16$) and $t = 3470.79$ ($X = 32$), the bandwidth-localized modulated prime norm $\mu(t_0; \Delta)$ drops strictly below $\Omega(t_0)$ already for $t_0 \gtrsim 5X$ ($t_0 = 93.4$ vs $T_{\mathrm{quad}} = 237.7$ at $X = 16$; $t_0 = 152.9$ vs $T_{\mathrm{quad}} = 2076.3$ at $X = 32$, a **$13.6\times$** drop below $T_{\mathrm{quad}}$).
   - **Rigorous continuum mechanism (Theorem 8):** On unrestricted $L^2(-L, L)$, $M_{t_0}^* P_L M_{t_0}$ is unitarily equivalent to $P_L$, and for any compactly supported bandpass filter $\chi_0$, the unregularized quotient still sees $\|P_L\|$ through the entire tail of $\widehat{\chi_0}$ at $s = -t_0$. Adding an arbitrarily small regularization floor $\eta\|h\|_2^2$ ($\eta > M_{L,\delta}\varepsilon_{\mathrm{stop}}^2$) absorbs the $s = -t_0$ leakage completely and gives a rigorous continuum local band constant $\Lambda_m(\eta)$. Numerical tests on $X = 16$ and $X = 32$ confirm $\Lambda_m(\eta = 10^{-10}) < \Omega(t_m)$ across $[150, 300]$ ($X = 16$, margins $+0.291$ to $+0.773$) and $[220, 340]$ ($X = 32$, margins $+0.128$ to $+0.320$, nearly $10\times$ below $T_{\mathrm{quad}}$ and $1.6 \times 10^6\times$ below Zhu $T_1$).
   - **Exact analytic gap and dual global obstacle:** All standard unconditional analytic tools (Baker/Rhin linear forms in logarithms, Montgomery–Vaughan $2k$-th moments, Vinogradov–Korobov zero-free regions) fail to control $\Lambda_m(\eta)$ uniformly across $\log t \in [C\log X, \sqrt{X}]$ (consistent with Soundararajan's resonance scale $\sqrt{\log T\log\log T} \sim X^{1/4}\sqrt{\log X} \ll \Omega(T) \sim \sqrt{X}$ being true empirically yet unproved unconditionally). Moreover, even if intermediate-band control reduced the cutoff to $T_0(X) = X^C$, the remaining finite low-frequency block still exhibits exponential eigenvalue collapse ($\kappa \sim 10^{-(5.3 e^{2L}-10)}$) and requires a separate structural lower-bound argument as $L_j \to \infty$ before Theorem 6 can produce the global operator $H$.

---

## 1. Narrowed Obstructions (Summary of Revisions to Log 29)

Both narrowing edits have been applied directly to [Log 29](29_audited_log8_log9_mollified_positivity_and_scaling_obstructions.md#L200-L230) and govern all conclusions below:

1. **Narrowed Theorem 5 (Frequency-Independent Tail Floor Only):**
   - *What is proved:* For every fixed $L > 0$, $T > 0$, and $\varepsilon > 0$, there exists $f \in C_c^\infty(-L, L)$ with $\int_{|t| \le T} |\widehat{f}(t)|^2\,dt < \varepsilon\|f\|_2^2$ and $\langle P_L f, f\rangle / \|f\|_2^2 \ge \|P_L\|_{L^2(-L, L)} - \varepsilon$. Hence no single frequency-independent constant $C_L < \|P_L\|_{L^2(-L, L)} = (1+o(1))e^L$ can replace $P_L$ uniformly on the entire tail $|t| > T$.
   - *What is NOT proved:* Theorem 5 does **not** force every valid cutoff for the full Weil form $Q$ to be doubly exponential. Kronecker recurrence only yields arbitrarily late returns $t_k \to \infty$ (where $\Omega(t_k) \gg \|P_L\|$). A smaller cutoff $T_0 \ll T_{\mathrm{quad}} := 2\pi e^{\|P_L\|}$ only requires bounding the localized prime form against $\Omega(t)$ at the *same* $t$ in the intermediate band $[T_0, T_{\mathrm{quad}}]$.
2. **Narrowed Factorization Obstruction (Local / Pointwise-Symbol Realizations Only):**
   - *What is proved:* Because $\Psi_L(t) = \Omega(t) - P_L(t)$ is strictly negative near $t = 0$ and near finite prime-phase resonances, $\Psi_L$ admits no positive Fourier-multiplier realization (nor any additive sum of translation-invariant pointwise-symbol forms), which accounts for the failure of the additive Sonin constructions tested in Logs 19–24.
   - *What is NOT proved:* Negativity of the pointwise symbol does **not** rule out nonlocal positive factorizations $Q(f, g) = \langle Jf, Jg\rangle$ (or sums of nonlocal maps $J_v$) that encode cancellations across the pole, prime shifts, and archimedean term. Any general no-go theorem requires an explicit locality assumption on the $J_v$.

---

## 2. Theorem 7: Audited Continuum Positivity at Total Support Length $\log 11 = 2.3979$

### 2.1 Statement and Verification Architecture

#### Theorem 7 (Unconditional Audited Continuum Positivity at Total Support Length $\log 11$)
*For every complex-valued function $f \in L^2(-\tfrac12\log 11, \tfrac12\log 11)$ (total support length $2L = \log 11 = 2.3978952728\dots$, prime comb $n \in \{2, 3, 4, 5, 7, 8, 9\}$, $A_L = 7.075005629\dots$), the Weil quadratic form satisfies*
$$Q(f, f) \ge 6.2961989 \times 10^{-49}\,\|f\|_2^2.$$
*More precisely, on real even functions $Q(f, f) \ge 6.2961989 \times 10^{-49}\|f\|_2^2$, and on real odd functions $Q(f, f) \ge 3.6938320 \times 10^{-45}\|f\|_2^2$.*

**Relation to prior work:** Zhu (`arXiv:2608.24827` v2) certified continuum positivity up to support length $2.0$ and withdrew an earlier uncertified claim at $2.38$. Theorem 7 crosses $2.38$ unconditionally to $2L = \log 11 \approx 2.3979$ using the Theorem 3 mollified high-pass prime-compression reduction — achieving a cutoff $T^\sharp = 880$ that is **$8.44\times$ below** Zhu's pointwise threshold $T_1 = 2\pi e^{A_L} = 7427.04$ and **$6.3\times$ below** Zhu §7's last pointwise dip ($t \approx 5548$).

**Key algorithmic upgrade for $\log 11$:** To hold the Kaiser–sinc Fourier quadrature error $\varepsilon_{\psi,q}$ far below the expected $\sim 10^{-49}$ minimum eigenvalue without paying the $O(n_u^2)$ Legendre-root cost of a single $n_u = 360$ panel, `certify_kaiser_sinc_data` in [certified_mollified_log9.py](../scripts/certified_mollified_log9.py) was upgraded to composite Gauss–Legendre panels on $[0, 1]$ exploiting even symmetry (`--n_u 92 --n_u_panels 6`, $552$ half-line nodes). Because the Kaiser envelope $I_0(\beta_k\sqrt{1 - s^2})$ is entire in $s$, each subpanel $[a_j, b_j] \subset [0, 1]$ admits a large Bernstein ellipse parameter $\rho = 2.2$, yielding $\varepsilon_{\psi,q} \le 1.655 \times 10^{-71}$ in only $33.8\text{ s}$.

### 2.2 Complete Audited Parameters and Error Budget (`data/certified_mollified_log11.json`)

| Parameter / Certified Quantity | Even Sector | Odd Sector | Notes / Proof Mechanism |
|---|---:|---:|---|
| Window $2L = \log 11$ ($L = \frac12\log 11$) | `2.3978952728` | `2.3978952728` | Prime comb $n \in \{2,3,4,5,7,8,9\}$, $A_L = 7.075005629$ |
| Kaiser–sinc mollifier $(\delta, f_c, \beta_k)$ | `(0.45, 455, 86)` | `(0.45, 455, 86)` | $M_{L,\delta}^{\mathrm{Schur}} = 3.66142779$ ($0.5175\,A_L$), $\|\psi\|_1 \le 65.174$ |
| Cutoff $T^\sharp$ vs Zhu $T_1$ | `880.0` vs `7427.04` | `880.0` vs `7427.04` | **$8.44\times$ below Zhu $T_1$**; analytic $\beta^* = 1.279480688$ for ALL $t \ge 880$ |
| Analytic stopband $\varepsilon_{\mathrm{stop}}$ ($t \ge 880$) | `1.619e-36` | `1.619e-36` | Closed-form Parseval–sinc bound (Theorem 3) |
| Kaiser quadrature bound $\varepsilon_{\psi,q}$ | `1.655e-71` | `1.655e-71` | 6 even panels $\times$ 92 certified GL nodes, ATAP Thm. 19.3 |
| Legendres $N$ (first discarded order) | `810` (`1620`) | `810` (`1621`) | Precision `dps = 86`, fixed-point `B = 260` bits |
| Symbol panels / total GL nodes $K$ | `53` / `7380` | `53` / `7380` | `max_n_gl = 177`, `eQ = 8.200e-76` (corrected ATAP 19.3) |
| Bessel & weight ball widths (`2^-260` ulp) | `max_j = 6`, `max_w = 5.03e7` | `max_j = 6`, `max_w = 5.03e7` | Zero-wrapping 3-zone Lyapunov/Green Bessel certifier |
| Per-entry enclosure error | `3.055e-64` | `3.057e-64` | Full `mpmath.iv` weight + Bessel + pole + truncation budget |
| Operator-norm enclosure error $c_{\mathrm{err}}$ | `2.475e-61` | `2.476e-61` | $N \times \text{entry\_err}$ ($12$ orders below $\kappa$) |
| Exact integer Cholesky residual $r$ | `2.849e-76` | `2.910e-76` | Bit-for-bit exact 18-bit chunked BLAS ($27$ orders below $\kappa$) |
| Tail diagonal / off-diagonal bounds $\varepsilon_D, \varepsilon_B$ | `1.322e-168`, `8.543e-78` | `1.400e-169`, `2.782e-78` | Robbins Stirling + `mp.iv` geometric tails ($29$ orders below $\kappa$) |
| $\lambda_{\min}$ Rayleigh upper bound (`upper_mass`) | `6.3597969e-49` (`7.22e-59`) | `3.7311435e-45` (`2.01e-55`) | Ground mode exponentially localized in low orders |
| **Certified lower bound $\kappa$** | **`6.2961989e-49`** | **`3.6938320e-45`** | Shift fraction `0.99`; **zero floating-point allowances** |
| Wall time (shared + sector) | `1196.1 s` + `579.1 s` | `545.6 s` | Total run time `2320.8 s` (`38.7 min`) on 4 workers |

### 2.3 Audited Continuum Positivity Progression ($1.6 \to \log 8 \to \log 9 \to \log 11$)

| Window ($2L$) | Method | $T^\sharp$ | Zhu $T_1$ | $T_1 / T^\sharp$ | $N$ | Certified $\kappa_{\mathrm{even}}$ | Certified $\kappa_{\mathrm{odd}}$ | Odd/Even Ratio | Zhu Law $10^{2.07L+1.32}$ |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|
| $1.6$ ($L=0.8$) | Audited Zhu | 200 | 119.0 | $0.60\times$ | 200 | $1.0174 \times 10^{-17}$ | $1.1296 \times 10^{-14}$ | $1110$ | $946$ |
| $\log 8$ ($2.0794$) | Audited Zhu §7 | 1560 | 2187.1 | $1.40\times$ | 1183 | $3.5483 \times 10^{-33}$ | $9.7616 \times 10^{-30}$ | $2751$ | $2967$ |
| $\log 9$ ($2.1972$) | **Theorem 3** | **720** | 3570.5 | **$4.96\times$** | **620** | $1.9722 \times 10^{-38}$ | $7.7243 \times 10^{-35}$ | $3917$ | $3927$ |
| $\log 11$ ($2.3979$) | **Theorem 3** | **880** | 7427.0 | **$8.44\times$** | **810** | **$6.2962 \times 10^{-49}$** | **$3.6938 \times 10^{-45}$** | $5867$ | $6336$ |

**Scaling takeaway from the audited progression:** Theorem 3 dramatically compresses the cutoff ($T^\sharp$ grows only $720 \to 880$ while $T_1$ more than doubles $3570 \to 7427$, cutting matrix dimension $N$ below the $\log 8$ Zhu §7 run even at $\log 11$). However, the true continuum minimum eigenvalue $\kappa_{\mathrm{even}}$ still collapses by **10.5 orders of magnitude** from $\log 9$ to $\log 11$ (closely tracking $\log_{10}\kappa_{\mathrm{even}} \approx -(5.3\,e^{2L} - 10)$, a direct reflection of the Landau–Widom / prolate-spheroidal concentration of the ground state of $Q|_{[-L, L]}$).

---

## 3. Intermediate-Band Prime-Phase Alignment vs $\Omega(t)$

Having narrowed Theorem 5, we address the sharp intermediate-band question:

> *Can we control near-alignment of the prime phases in the band $t \in [T_0, T_{\mathrm{quad}}]$ where $\Omega(t) \sim \log(t/2\pi)$ is still strictly smaller than $\|P_L\|_{L^2(-L, L)} \sim e^L$ (i.e., $T_{\mathrm{quad}} := 2\pi e^{\|P_L\|} \sim 2\pi \exp(e^L)$)?*

### 3.1 Pointwise Peaks vs Bandwidth-Localized Modulated Prime Norm

For $f(u) = e^{i t_0 u} g(u)$ with $g \in L^2(-L, L)$ (frequency localized near $t_0$), Parseval gives
$$\frac{1}{2\pi}\int_{\mathbb{R}} P_L(t)\,|\widehat{f}(t)|^2\,dt = \langle P_L^{(t_0)} g, g\rangle_{L^2(-L, L)}, \qquad (P_L^{(t_0)} g)(u) := \sum_{n < e^{2L}} \frac{\Lambda(n)}{\sqrt{n}}\Big(e^{-it_0\log n} g(u - \log n) + e^{it_0\log n} g(u + \log n)\Big).$$

A critical structural distinction emerges immediately:
1. **Unrestricted unitary equivalence:** On the full space $L^2(-L, L)$, $P_L^{(t_0)} = M_{t_0}^* P_L M_{t_0}$ (where $(M_{t_0} g)(u) = e^{i t_0 u} g(u)$) is **unitarily equivalent** to $P_L$. Thus $\|P_L^{(t_0)}\|_{L^2(-L, L)} = \|P_L\|_{L^2(-L, L)}$ identically for every $t_0$, because an unrestricted envelope $g(u) = e^{-i t_0 u}\phi_{\max}(u)$ can undo the carrier modulation $e^{i t_0 u}$ and move back to $t = 0$.
2. **Bandwidth-localized modulated norm $\mu(t_0; \Delta)$:** Restricting the envelope $g$ to the low-degree Legendre subspace $V_M = \operatorname{span}\{e_0, \dots, e_{M-1}\} \subset L^2(-L, L)$ (characteristic bandwidth $\Delta \sim M/L$) defines $\mu(t_0; M) := \|\Pi_{V_M} P_L^{(t_0)} \Pi_{V_M}\|$. As verified in [sandwiched_band_norm.json](../data/sandwiched_band_norm.json):
   - When $\Delta > t_0$, $V_M$ contains $e^{-it_0 u}\phi_{\max}(u)$ and $\mu(t_0; M)$ jumps right back to $\|P_L\|$: e.g., at $X = 8, t_0 = 45.32$ ($\Omega = 1.976$), $\mu = 1.443$ ($M=6, \Delta \approx 6$), $1.613$ ($M=15, \Delta \approx 14$), $1.686$ ($M=30, \Delta \approx 29$), jumping to $2.038 \approx \|P_L\| = 2.047$ at $M = 60$ ($\Delta \approx 58 > 45.32$).
   - When $\Delta \ll t_0$, the modulation cannot be undone and **genuine intermediate-band cancellation occurs**, even directly on top of severe pointwise peaks where $P_L(t_0) \gg \Omega(t_0)$!

**Pointwise $P_L(t)$ vs Bandwidth-Localized Modulated Norm across $X = 7 \dots 32$ ([intermediate_band_alignment.json](../data/intermediate_band_alignment.json), [sandwiched_band_norm.json](../data/sandwiched_band_norm.json)):**

| $X = e^{2L}$ | $A_L$ | $\|P_L\|$ | $T_{\mathrm{quad}}$ | Zhu $T_1$ | Last pointwise $P_L(t) > \Omega(t)$ (in scan) | Last band-norm $\mu(t) > \Omega(t)$ ($[15, T_{\mathrm{quad}}]$) | Ratio $t_{\mathrm{last}}^{\mathrm{op}} / T_{\mathrm{quad}}$ | Example deep in intermediate band ($P_L(t_0)$ vs $\mu(t_0; \Delta)$ vs $\Omega(t_0)$) |
|---:|---:|---:|---:|---:|---:|---:|---:|---|
| 7 | 4.382 | 1.762 | 36.6 | 502 | 281.03 | 34.44 | 0.941 | — |
| 8 | 5.853 | 2.047 | 48.7 | 2187 | 281.03 | 45.43 | 0.934 | $t_0=281.03$: $P_L=5.363$, $\mu(\Delta\!\approx\!58)=1.950 < \Omega=3.801$ |
| 9 | 6.343 | 2.278 | 61.3 | 3571 | 281.03 | 54.41 | 0.888 | — |
| 11 | 7.075 | 2.688 | 92.4 | 7427 | 281.03 | 64.89 | 0.702 | — |
| 16 | 9.944 | 3.633 | 237.7 | $1.31\times 10^5$ | 1178.65 | **93.40** | **0.393** | $t_0=1178.65$: $P_L=7.545 > \Omega=5.234$, yet $\mu(\Delta\!\approx\!43)=3.095 < \Omega$ |
| 32 | 17.874 | 5.801 | 2076.3 | $3.64\times 10^8$ | 3470.79 | **152.88** | **0.074** | $t_0=281.03$: $\mu(\Delta\!\approx\!35)=3.390 < \Omega=3.801$ ($7.4\times$ below $T_{\mathrm{quad}}$) |

Notice the striking trend in the penultimate column: while $T_{\mathrm{quad}} \sim 2\pi e^{e^L}$ explodes exponentially in $\sqrt{X}$ and pointwise dips $P_L(t) > \Omega(t)$ still occupy $0.38\%$ of $[20000, 100000]$ at $X = 32$ and $1.25\%$ at $X = 64$, the last exceedance of the bandwidth-localized operator norm drops monotonically as a fraction of $T_{\mathrm{quad}}$ ($0.934 \to 0.702 \to 0.393 \to 0.074$), scaling only like $t_{\mathrm{last}}^{\mathrm{op}} \approx 5 X$!

---

### 3.2 Rigorous Continuum Mechanism: Regularized Gabor Band-Partitioned Prime Compression (Theorem 8)

How do we turn the bandwidth-localized suppression $\mu(t_0; \Delta) < \Omega(t_0)$ into a **valid continuum inequality on the entire space $L^2(-L, L)$** without committing the Legendre boundary-jump error or the compact-support entire-tail trap?

**The compact-support entire-tail trap:** Suppose $\chi_0 \in L^1(-\delta/2, \delta/2)$ is a real, even, compactly supported bandpass window ($\widehat{\chi_0}$ concentrated on $[-\Delta, \Delta]$ with $|\widehat{\chi_0}(s)| \le \varepsilon_{\mathrm{stop}}$ for $|s| \ge \Delta_{\mathrm{stop}}$), and let $\chi_m(u) = e^{i t_m u}\chi_0(u)$ so $\widehat{\chi_m}(t) = \widehat{\chi_0}(t - t_m)$. Setting $h(u) = e^{-i t_m u} f(u) \in L^2(-L, L)$ and $C_{\chi_0} h := \chi_0 * h \in L^2(-L', L')$ ($L' = L + \delta/2$), Parseval gives the exact identity
$$\frac{1}{2\pi}\int_{\mathbb{R}} |\widehat{\chi_m}(t)|^2 P_L(t)\,|\widehat{f}(t)|^2\,dt = \langle P_L^{(t_m)} C_{\chi_0} h,\, C_{\chi_0} h\rangle_{L^2(-L', L')}.$$
Because $\chi_0$ has compact support, $\widehat{\chi_0}$ is an entire function and cannot vanish identically near $s = -t_m$. Hence taking $h(u) = e^{-i t_m u}\phi_{\max}(u)$ yields a nonzero tiny output $C_{\chi_0} h$ of norm $\sim \varepsilon_{\mathrm{stop}}$ whose Rayleigh quotient $\langle P_L^{(t_m)} C_{\chi_0} h, C_{\chi_0} h\rangle / \|C_{\chi_0} h\|_2^2$ STILL approaches $\|P_L\|_{L^2(-L', L')}$! Thus the **unregularized** ratio cannot beat $\|P_L\|$.

**The exact fix (Theorem 8):** Adding a tiny regularization floor $\eta\|h\|_2^2$ with $\eta > M_{L,\delta}\varepsilon_{\mathrm{stop}}^2$ completely absorbs the $O(\varepsilon_{\mathrm{stop}}^2)$ stopband leakage at $s = -t_m$ without changing the passband spectrum:

#### Theorem 8 (Regularized Gabor Band-Partitioned Prime-Compression Inequality)
*Let $L > 0$, $\delta > 0$, $L' = L + \delta/2$, and let $\chi_0 \in L^1(-\delta/2, \delta/2)$ be real and even. Given centers $\{t_m\}_{m=1}^M \subset [T_0, T_{\mathrm{quad}}]$ and an outer high-pass mollifier $\psi_{\mathrm{hi}} \in L^1(-\delta/2, \delta/2)$ such that*
$$W_{\mathrm{band}}(t) := \sum_{m=1}^M \big(|\widehat{\chi_0}(t - t_m)|^2 + |\widehat{\chi_0}(t + t_m)|^2\big) + \big(1 - \widehat{\psi_{\mathrm{hi}}}(t)\big)^2 \le 1 \qquad \forall t \in \mathbb{R},$$
*and given regularization floors $\eta_m > 0$, define for each band $m$ the regularized local operator constant*
$$\Lambda_m(\eta_m) := \inf\Big\{\lambda \in \mathbb{R} : C_{\chi_0}^*\big(P_L^{(t_m)} - \lambda I\big) C_{\chi_0} \le \eta_m I \;\text{ on } L^2(-L, L)\Big\} \le \|P_L\|_{L^2(-L', L')}.$$
*Then for **every** $f \in L^2(-L, L)$,*
$$\frac{1}{2\pi}\int_{\mathbb{R}} P_L(t)\,|\widehat{f}(t)|^2\,dt \le \frac{1}{2\pi}\int_{\mathbb{R}} \Big[\big(1 - W_{\mathrm{band}}(t)\big) P_L(t) + \sum_{m=1}^M \Lambda_m(\eta_m)\big(|\widehat{\chi_0}(t - t_m)|^2 + |\widehat{\chi_0}(t + t_m)|^2\big) + M_{L,\delta}\big(1 - \widehat{\psi_{\mathrm{hi}}}(t)\big)^2\Big]|\widehat{f}(t)|^2\,dt + \Big(2\sum_{m=1}^M \eta_m\Big)\|f\|_2^2.$$

**Proof.** Split $P_L(t) = (1 - W_{\mathrm{band}}(t)) P_L(t) + \sum_{m=1}^M (|\widehat{\chi_0}(t - t_m)|^2 + |\widehat{\chi_0}(t + t_m)|^2) P_L(t) + (1 - \widehat{\psi_{\mathrm{hi}}}(t))^2 P_L(t)$. For the outer high-pass term, Theorem 3 gives $\langle P_L(f - \psi_{\mathrm{hi}}*f), f - \psi_{\mathrm{hi}}*f\rangle \le M_{L,\delta}\|f - \psi_{\mathrm{hi}}*f\|_2^2$. For each band $+t_m$, setting $h_m(u) = e^{-i t_m u} f(u)$ gives $\|h_m\|_2 = \|f\|_2$ and
$$\frac{1}{2\pi}\int_{\mathbb{R}} |\widehat{\chi_0}(t - t_m)|^2 P_L(t)\,|\widehat{f}(t)|^2\,dt = \langle C_{\chi_0}^* P_L^{(t_m)} C_{\chi_0} h_m, h_m\rangle \le \Lambda_m(\eta_m)\|C_{\chi_0} h_m\|_2^2 + \eta_m\|h_m\|_2^2 = \frac{\Lambda_m(\eta_m)}{2\pi}\int_{\mathbb{R}} |\widehat{\chi_0}(t - t_m)|^2 |\widehat{f}(t)|^2\,dt + \eta_m\|f\|_2^2.$$
The symmetric band $-t_m$ satisfies the identical bound with $h_{-m}(u) = e^{i t_m u} f(u)$ (since $P_L^{(-t_m)} = \overline{P_L^{(t_m)}}$ has identical real spectrum). Summing over $m = 1, \dots, M$ completes the proof. $\square$

**Why the additive floor $2\sum \eta_m \|f\|_2^2$ is negligible on any finite window:** Choosing a Kaiser–sinc bandpass window $\chi_0$ with $\beta_k = 64$ gives $\varepsilon_{\mathrm{stop}} \sim 10^{-27}$, allowing $\eta_m = 10^{-52} \ll \kappa_{\mathrm{even}}(L)$ (or whatever precision matches the window), so the entire additive floor $2\sum \eta_m$ is harmlessly absorbed into the low-frequency block shift!

**Numerical Verification of Theorem 8 ([gabor_band_compression.json](../data/gabor_band_compression.json)):**
Discretizing $L^2(-L, L)$ at cell width $\Delta u = 0.01$ (Nyquist $\pi/\Delta u \approx 314$, so the counter-modulation frequency $s = -t_0$ **is explicitly present inside the discrete space** for $t_0 \le 300$) with Kaiser–sinc bandpass window $\delta = 0.4$, $f_c = 40$, $\beta_k = 16$ ($\varepsilon_{\mathrm{stop}} = 2.79 \times 10^{-8}$):

| $X = e^{2L}$ | $\|P_L\|_{L'}$ | $T_{\mathrm{quad}}$ | Band center $t_0$ | $\Omega(t_0)$ | $\Lambda_m(\eta = 10^{-10})$ | $\Lambda_m(\eta = 10^{-12})$ | Margin $\Omega(t_0) - \Lambda_m(10^{-10})$ |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 16 | 4.358 | 237.7 | 150.0 | 3.173 | **2.882** | 2.903 | **+0.291** |
| 16 | 4.358 | 237.7 | 200.0 | 3.460 | **2.899** | 2.929 | **+0.562** |
| 16 | 4.358 | 237.7 | 250.0 | 3.684 | **3.085** | 3.104 | **+0.599** |
| 16 | 4.358 | 237.7 | 300.0 | 3.866 | **3.093** | 3.114 | **+0.773** |
| 32 | 7.097 | 2076.3 | 180.0 | 3.355 | 3.422 | 3.444 | -0.067 |
| 32 | 7.097 | 2076.3 | **220.0** | 3.556 | **3.428** | 3.458 | **+0.128** |
| 32 | 7.097 | 2076.3 | **281.0** | 3.801 | **3.481** | 3.515 | **+0.320** |
| 32 | 7.097 | 2076.3 | **340.0** | 3.991 | **3.719** | 3.741 | **+0.272** |

*(Leakage-threshold sanity check at $X = 16$ with shallower stopband $\beta_k = 6$, $\varepsilon_{\mathrm{stop}} = 4.92 \times 10^{-4}$: lowering $\eta$ from $10^{-4}$ down to $10^{-12}$ raises $\Lambda_m$ at $t_0 = 150$ from $2.829$ to $3.113$, directly confirming the onset of entire-tail leakage as $\eta$ approaches $|\widehat{\chi_0}(t_0)|^2$.)*

Thus **Theorem 8 breaks the $T_{\mathrm{quad}} = 2\pi e^{\|P_L\|}$ barrier numerically**: at $X = 32$ ($2L = 3.466$, $T_{\mathrm{quad}} = 2076$, Zhu $T_1 = 3.64 \times 10^8$), $\Lambda_m(\eta)$ already drops below $\Omega(t_m)$ by $t_m = 220$ — nearly **$10\times$ below $T_{\mathrm{quad}}$** and **$1.6 \times 10^6\times$ below Zhu $T_1$**.

---

### 3.3 Analytic Crossover Audit: Why Known Unconditional Estimates Still Miss $\log t \in [C\log X, \sqrt{X}]$

Theorem 8 converts the intermediate-band cutoff question into one precise analytic target:

> **Missing Intermediate-Band Lemma:** Prove unconditionally (for $X = e^{2L} \to \infty$) that there exist $T_0(X) = X^{O(1)}$, bandwidth $\Delta(X)$, and $\eta_m$ with $\sum \eta_m \to 0$ such that
> $$\sup_{T_0(X) \le t_m \le 2\pi e^{\|P_L\|}} \big(\Lambda_m(\eta_m) - \Omega(t_m)\big) \le -\beta_0 < 0.$$

Checking every standard analytic number theory tool in the intermediate band $\log t \in [C\log X, \sqrt{X}]$ ([intermediate_band_alignment.json](../data/intermediate_band_alignment.json)) shows cleanly why none currently proves this lemma:

| Analytic Tool | What It Controls | Threshold / Saving in Intermediate Band $\log t \in [C\log X, \sqrt{X}]$ | Verdict |
|---|---|---|---|
| **Baker / Rhin linear forms in $\log p$** | Simultaneous alignment of $2$–$3$ primes ($p = 2, 3, 5$) | Continued-fraction convergents of $\log 3/\log 2$ already achieve $\cos(t\log 3) = 0.99982$ at $t = 480.43$ ($k_2=53, k_3=84$, $\cos(t\log 5)=0.925$); worst-case simultaneous bounds only reach $t \sim \exp(\Theta(X/\log X))$ | Too coarse; allows early low-prime alignment and gives no uniform saving across $\pi(X)$ primes |
| **Montgomery–Vaughan $2k$-th moment** ($k = \lfloor \log T/\log X\rfloor$) | Mean-value bound $\int_T^{2T} |P_L(t)|^{2k} dt \ll T (k!\, \sigma_L^{2k})$ + Sobolev/Markov bad-set measure | Bad-set measure drops below dip width $\sim 1/\log X$ only for $\log T \gtrsim 8 X\log X$ (`355` at $X=16$, `887` at $X=32$, `1.1e8` at $X=10^6$) | Worse than Zhu's pointwise $\log T_1 \approx 4\sqrt{X}$ (`16`, `22.6`, `4000`) |
| **Vinogradov–Korobov zero-free region** | Perron formula for $\sum_{n < X} \Lambda(n) n^{-1/2-it}$ via $1 - \beta \ge c(\log T)^{-2/3}(\log\log T)^{-1/3}$ | At $\log T = \sqrt{X}$, exponent saving $(\log X)(1-\beta) \sim c(\log X)^{2/3} X^{-1/3} \to 0$: only `1.58e-2` at $X=32$, `7.90e-3` at $X=1024$, `1.26e-3` at $X=10^6$. Even a fixed strip $\beta \le 1-\delta$ leaves $X^{1/2-\delta}$ | Fails asymptotically; a fixed zero-free strip still leaves doubly exponential $T \sim \exp(X^{1/2-\delta})$ |
| **Soundararajan resonance scale** (heuristic / lower bound) | Expected maximal size of Dirichlet polynomial $\sum_{n<X}\Lambda(n) n^{-1/2-it}$ on $[T, 2T]$ | $\sim \sqrt{\log T \cdot \log\log T}$; at $\log T = \sqrt{X}$ gives $X^{1/4}\sqrt{\log X}$ (`3.13` vs $\Omega = 5.66$ at $X=32$; `83.1` vs $\Omega = 1000$ at $X=10^6$) | **Matches our empirical discovery** that $\Lambda_m(\eta) < \Omega(t_m)$ holds for $t \gtrsim 5X$, but proving a matching *upper* bound unconditionally is an open problem closely tied to Lindelöf/RH! |

### 3.4 Two Independent Obstacles Separating Theorem 8 from Global Exhaustion ($L_j \to \infty$)

Even if the Missing Intermediate-Band Lemma above were proved unconditionally (reducing the high-frequency cutoff from doubly exponential $2\pi e^{e^L}$ to polynomial $T_0(X) = X^C$), **a second independent obstacle remains** before Theorem 6 ([Log 29 §5.2](29_audited_log8_log9_mollified_positivity_and_scaling_obstructions.md#L231-L243)) can be invoked:

1. **Obstacle A (Intermediate-band analytic prime-phase control):** Proving $\Lambda_m(\eta_m) < \Omega(t_m) - \beta_0$ uniformly for $t_m \in [T_0(X), 2\pi e^{\|P_L\|}]$ as $X \to \infty$ without certifying each band numerically.
2. **Obstacle B (Positivity of the growing finite low-frequency block):** On $|t| \le T_0(X)$, the finite Legendre block still has dimension $N \gtrsim L T_0(X)$ and minimum eigenvalue collapsing super-exponentially in $L$ ($\kappa_{\mathrm{even}} \approx 10^{-33}$ at $\log 8$, $10^{-38}$ at $\log 9$, $6.3 \times 10^{-49}$ at $\log 11$). Certifying each finite block numerically can push $2L$ further ($\log 11 \to \log 13 \to \dots$), whereas proving the exhaustion lower bound $Q|_{[-L_j, L_j]} \ge -\eta_j\|\cdot\|_2^2$ ($\eta_j \to 0$) for *all* $L_j \to \infty$ requires a genuinely structural (non-numeric) lower bound on the low-frequency block — or a global nonlocal positive factorization $Q(f, g) = \langle Jf, Jg\rangle$.

Once both obstacles are overcome (giving $Q|_{[-L_j, L_j]} \ge -\eta_j\|\cdot\|_2^2$ with $\eta_j \to 0$), Theorem 6 unconditionally constructs the Hilbert space $\mathcal{H}_Q$, the strongly continuous unitary dilation group $U_t = e^{-itH}$, the unique self-adjoint generator $H$, spectral reality $\operatorname{Re}\rho = \frac12$, and the unitary equivalence $\mathcal{H}_Q \cong L^2(\mathbb{R}, \sum_{\gamma\text{ distinct}} m_\gamma \delta_\gamma)$ (with simple eigenvalues and zero multiplicities $m_\gamma$ appearing as spectral weights, not eigenspace dimensions).

---

## 4. Updated Master Ledger (Through Log 30)

| Category | Item | Status / Quantitative Result | Source / Verification |
|---|---|---|---|
| **Continuum Theorem (Unconditional)** | Audited Weil positivity on support $\log 11 = 2.3979$ (**Theorem 7**, past Zhu's withdrawn $2.38$) | $Q(f, f) \ge 6.2961989 \times 10^{-49}\|f\|_2^2$ (complex $f$; odd: $3.6938320 \times 10^{-45}$) at $T^\sharp = 880, N = 810$ ($8.44\times$ below Zhu $T_1 = 7427.04$); $c_{\mathrm{err}} \le 2.48\times 10^{-61}$, exact $r \le 2.91\times 10^{-76}$ | [certified_mollified_log11.json](../data/certified_mollified_log11.json), [certified_mollified_log9.py](../scripts/certified_mollified_log9.py) |
| **Continuum Theorem (Unconditional)** | Audited Weil positivity on supports $1.6$, $\log 8$, $\log 9$ (Theorems 1 & 4) | $1.017\times 10^{-17}$ ($1.6$), $3.548\times 10^{-33}$ ($\log 8$), $1.972\times 10^{-38}$ ($\log 9$); complex $f$, zero float allowances | [certified_window_positivity.json](../data/certified_window_positivity.json), [certified_mollified_log9.json](../data/certified_mollified_log9.json) |
| **Continuum Theorem (Unconditional)** | Mollified high-pass prime compression (Theorem 3) & Regularized Gabor band compression (**Theorem 8**) | Theorem 3 replaces $A_L$ by $M_{L,\delta}^{\mathrm{Schur}} \le A_L/2$ on $|t| \ge T^\sharp$; Theorem 8 decomposes the intermediate band into regularized local norms $\Lambda_m(\eta_m) + 2\sum \eta_m\|f\|_2^2$, eliminating the compact-support entire-tail trap | Log 29 §4.2, Log 30 §3.2 |
| **Continuum Theorem (Unconditional)** | Narrowed Kronecker wavepacket obstruction (Theorem 5) & local factorization obstruction | Rules out any **frequency-independent** tail constant $C_L < \|P_L\|_{L^2(-L, L)}$ and any positive **Fourier-multiplier / pointwise-symbol** realization of $\Psi_L$; does *not* rule out intermediate-band control or nonlocal positive factorizations | Log 29 §§4.3, 5.1; Log 30 §1 |
| **Continuum Theorem (Conditional)** | Exhaustion-to-operator passage (Theorem 6) | $Q|_{[-L_j, L_j]} \ge -\eta_j\|\cdot\|_2^2$ ($\eta_j \to 0$) $\implies$ RH, global self-adjoint $H$ on $\mathcal{H}_Q \cong L^2(\sum m_\gamma \delta_\gamma)$ (distinct ordinates simple; $m_\gamma$ as spectral weights) | Log 29 §5.2 |
| **Exact Finite-Algebra Result** | Exact spline-pencil simplicity on $[0, \log 8]$ (Theorem 2) | $\lambda_2/\lambda_1 > 16.4939$ ($q=15, n=42$) and $> 18.3045$ ($q=20, n=57$) on exact $(G, B)$; distinct from Suzuki's unshifted local differentiation extensions | [certified_spline_simplicity.json](../data/certified_spline_simplicity.json) |
| **Numerical Observation** | Intermediate-band prime-phase suppression vs $\Omega(t)$ | Bandwidth-localized norm $\mu(t_0; \Delta) < \Omega(t_0)$ for $t_0 \gtrsim 5X$ ($t = 152.9$ vs $T_{\mathrm{quad}} = 2076.3$ at $X = 32$); Theorem 8 regularized Gabor norm $\Lambda_m(10^{-10}) < \Omega(t_m)$ across $[150, 300]$ ($X=16$) and $[220, 340]$ ($X=32$, nearly $10\times$ below $T_{\mathrm{quad}}$) | [intermediate_band_alignment.json](../data/intermediate_band_alignment.json), [sandwiched_band_norm.json](../data/sandwiched_band_norm.json), [gabor_band_compression.json](../data/gabor_band_compression.json) |
| **Open Problems / Conjectures** | (A) Unconditional intermediate-band bound $\Lambda_m(\eta_m) < \Omega(t_m)$ on $[X^C, 2\pi e^{\|P_L\|}]$; (B) Structural lower bound on growing low-frequency block ($L_j \to \infty$) | Both **OPEN** (together equivalent to RH). Baker/Rhin, Montgomery–Vaughan moments, and Vinogradov–Korobov all fall short of $\log t \in [C\log X, \sqrt{X}]$ | Log 30 §§3.3–3.4 |

---

## 5. Reproducibility Commands

All computations reproduce inside `c:\Users\Lenovo\Downloads\hilbert-polya`:

```powershell
# 1. Audited continuum positivity at total support length log 11 = 2.3979 (even & odd, zero float allowances)
python scripts/certified_mollified_log9.py --X 11 --delta 0.45 --fc 455 --beta_k 86 --T 880 --N 810 --n_u 92 --n_u_panels 6 --dps 86 --bits 260 --workers 4 --hmax 12 --out data/certified_mollified_log11.json

# 2. Intermediate-band prime-phase alignment scan and analytic crossover audit
python scripts/intermediate_band_alignment.py

# 3. Bandwidth-localized Legendre modulated prime norm verification
python scripts/verify_sandwiched_band_norm.py

# 4. Regularized Gabor band-partitioned compression verification (Theorem 8)
python scripts/test_gabor_band_compression.py
```
