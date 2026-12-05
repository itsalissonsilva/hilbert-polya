# Research Log 32: Lattice Stopband Leakage Bound (Theorem 10), Three-Way Error Separation, and Audited $X = 32$ Intermediate-Band Positivity (Theorem 11)

**Date:** 2026-12-02  
**Workspace:** `c:\Users\Lenovo\Downloads\hilbert-polya`  
**Follow-up to:** [Log 31](31_certified_gabor_intermediate_band_and_global_hinge.md)  
**Primary Artifacts:**
- Lattice stopband verification & $O(\log X)$ scaling: [lattice_stopband_and_X32.json](../data/lattice_stopband_and_X32.json) via [verify_lattice_stopband_and_X32.py](../scripts/verify_lattice_stopband_and_X32.py)
- $X = 32$ narrower-window 3-way mechanism & eigenvector diagnostic: [X32_inband_mechanism.json](../data/X32_inband_mechanism.json) via [probe_X32_inband_mechanism.py](../scripts/probe_X32_inband_mechanism.py)
- Audited $X = 32$ intermediate-band certificate on $[280, 380]$: [certified_gabor_band_X32.json](../data/certified_gabor_band_X32.json) via [certify_gabor_band_X16.py](../scripts/certify_gabor_band_X16.py)

---

## Executive Summary

1. **Theorem 10 (Exact Lattice Stopband Shortcut — Independent of Band Count $M$ and $\delta$):**
   Summing the stopband leakage weights at each frequency $t$ *before* taking the supremum eliminates the conservative factor of $M$ from [Log 31](31_certified_gabor_intermediate_band_and_global_hinge.md). On the exact Kaiser tight-frame lattice $t_m = m h_t$ ($h_t = 2\pi/\delta$), the rescaled variable $x_m = \frac{\delta}{2}(t - m h_t) = \frac{\delta t}{2} - m\pi$ has **$\delta$-independent spacing $\pi$**, yielding the exact closed-form bound for **any** selected set of bands $S \subseteq \mathbb{Z}$ (even infinitely many) and any cutoff $\Delta = 2a/\delta$ ($a > \beta$):
   $$\sup_{t \in \mathbb{R}} \sum_{\substack{m \in S \\ |t - m h_t| > \Delta}} |\widehat{\chi_0}(t - m h_t)|^2 \le S_{\mathrm{lat}}(\beta, a) := 2(c_0\delta)^2\left(\frac{1}{a^2 - \beta^2} + \frac{1}{2\pi\beta}\log\!\left(\frac{a + \beta}{a - \beta}\right)\right).$$
   For fixed $\kappa = a/\beta > 1$, $(c_0\delta)^2 \sim 4\sqrt{\pi}\beta^{3/2}e^{-2\beta}$ gives the exact asymptotic law
   $$S_{\mathrm{lat}}(\beta, \kappa\beta) = \left(\frac{4}{\sqrt{\pi}}\log\!\left(\frac{\kappa + 1}{\kappa - 1}\right) + O(\beta^{-1})\right)\beta^{1/2}e^{-2\beta}.$$
   Consequently, **$\beta = O(\log X)$** (e.g. $\beta = \log X + 6$) drives the aggregate stopband leakage $E_{\mathrm{stop}}^{\mathrm{lat}} = C_{\mathrm{out}}\,S_{\mathrm{lat}} = O(X^{-3/2}\sqrt{\log X}) \to 0$ even over $M \sim e^{\sqrt{X}}$ bands (at $X = 10^{12}$, $\beta = 33.63$ vs Log 31's conservative $500{,}059$, yielding $E_{\mathrm{stop}}^{\mathrm{lat}} = 1.03 \times 10^{-21}$).
2. **Strict Three-Way Error Separation & $X = 32$ Physical Mechanism:**
   Separating **(Q1)** aggregate lattice stopband leakage $E_{\mathrm{stop}}^{\mathrm{lat}}$, **(Q2)** finite Legendre compression & enclosure error $E_{\mathrm{comp}}$, and **(Q3)** the actual in-band lower bound ($\beta_m$ and in-band floor $\eta_{\mathrm{in}, m}$) on $X = 32$ reveals two decisive features:
   - **$\delta$ vs $\beta$ separation:** Keeping $\delta$ small ($\delta \in [0.4, 0.5]$) keeps the main lobe $\sigma_s = 2\sqrt{\beta}/\delta$ wide enough to average out interior prime peaks (at $\delta = 0.8, \beta = 14$, an interior mode at $t = 297.0$ drives $\beta_m = -0.089$, whereas at $\delta = 0.5, \beta \in \{10, 12, 14\}$ all bands $t_m \ge 251$ have $\beta_m \ge +0.085$ to $+0.133$).
   - **Boundary-slice origin of $\eta_{\mathrm{in}, m}$:** Eigenvector diagnostics prove that $91\%$–$97\%$ of the tiny negative in-band eigenvalues (`-2.12e-11` at $\beta = 12$, `-6.58e-13` at $\beta = 14$) sit right at the **hard truncation boundary $|s| \approx \Delta$** (slicing a prime peak across the step cutoff). Thus Theorem 10 completely removes the factor of $M$ from **(Q1)**, while scaling **(Q3)** across $M \sim e^{\sqrt{X}}$ bands still requires either localizing $\eta_{\mathrm{in}, m}$ in frequency (so overlap is $O(\beta)$ rather than $M$) or proving $\eta_{\mathrm{in}, m} = 0$ on a smooth decomposition.
3. **Theorem 11 (Audited Continuum Intermediate-Band Positivity on $X = 32$, $[280, 380]$):**
   Using the narrower $\beta = 14$ tight frame ($\delta = 1/2$, $h_t = 4\pi$, $\Delta_{\mathrm{int}} = 65$, $M = 14$ positive bands $m \in [20, 33]$, $N = 245$, `dps = 56`, `B = 160`, zero floating-point allowances), we certify on **$X = 32$ ($2L = \log 32 = 3.4657$, $T_{\mathrm{quad}} = 2076.3$, Zhu $T_1 = 3.64 \times 10^8$)** that for **every complex-valued** $f \in L^2(-\frac12\log 32, \frac12\log 32)$:
   $$\frac{1}{2\pi}\int_{\mathbb{R}} \mathcal{W}(t)\big(\Omega(t) - P_L(t)\big)|\widehat{f}(t)|^2\,dt \ge 0.0971\,\frac{1}{2\pi}\int_{\mathbb{R}} \mathcal{W}(t)|\widehat{f}(t)|^2\,dt - 9.94024 \times 10^{-10}\,\|f\|_2^2,$$
   with certified 3-way budget **$Q1(E_{\mathrm{stop}}^{\mathrm{lat}}) = 5.180 \times 10^{-10}$**, **$Q2(E_{\mathrm{comp}}) = 1.673 \times 10^{-29}$**, **$Q3(E_{\mathrm{in}}) = 4.760 \times 10^{-10}$**, exact $0 \le \mathcal{W}(t) \le 1$, gapless coverage $\varepsilon_{\mathrm{flat}} \le 1.216 \times 10^{-4}$ on $[280, 380]$, and strictly positive assembled symbol $\widetilde{\Psi}_{\mathrm{band}}(t) \ge \mathbf{+0.0953767}$ for **every** $t \in [280, 380] \cup [-380, -280]$ — **$7.4\times$ below $T_{\mathrm{quad}}$** and **$1.3 \times 10^6\times$ below Zhu $T_1$**.

---

## 1. Theorem 10: Exact Lattice Stopband Leakage Bound

#### Theorem 10 (Band-Count-Independent Lattice Stopband Bound)
*Let $\chi_0(u) = c_0 I_0\big(\beta\sqrt{1-(2u/\delta)^2}\big)\mathbf{1}_{|u|\le\delta/2}$ be the normalized pure Kaiser tight-frame window of [Log 31 §1.1](31_certified_gabor_intermediate_band_and_global_hinge.md#L40-L60) with spacing $h_t = 2\pi/\delta$, and let $\Delta = 2a/\delta$ with $a > \beta > 0$. Then for **every** subset $S \subseteq \mathbb{Z}$ (finite or infinite) and **every** $t \in \mathbb{R}$,*
$$\sum_{\substack{m \in S \\ |t - m h_t| > \Delta}} |\widehat{\chi_0}(t - m h_t)|^2 \le S_{\mathrm{lat}}(\beta, a) := 2(c_0\delta)^2\left(\frac{1}{a^2 - \beta^2} + \frac{1}{2\pi\beta}\log\!\left(\frac{a + \beta}{a - \beta}\right)\right).$$
*In particular, for any fixed $\kappa = a/\beta > 1$, as $\beta \to \infty$,*
$$S_{\mathrm{lat}}(\beta, \kappa\beta) = \left(\frac{4}{\sqrt{\pi}}\log\!\left(\frac{\kappa + 1}{\kappa - 1}\right) + O(\beta^{-1})\right)\beta^{1/2}e^{-2\beta}.$$
*Consequently, for any symmetric selection of bands $S \subseteq \mathbb{Z}\setminus\{0\}$ and any $\beta_{\mathrm{band}} \ge 0$, setting $C_{\mathrm{out}} := A_L + \beta_{\mathrm{band}} - \Omega(0)$ gives, for **every** $f \in L^2(-L, L)$,*
$$\sum_{m \in S} \frac{1}{2\pi}\int_{|t - t_m| > \Delta} |\widehat{\chi_0}(t - t_m)|^2 \big(\Omega(t) - P_L(t) - \beta_{\mathrm{band}}\big)|\widehat{f}(t)|^2\,dt \ge -C_{\mathrm{out}}\,S_{\mathrm{lat}}(\beta, a)\,\|f\|_2^2.$$

**Proof.** Swap the finite sum over $m \in S$ with the integral over $t \in \mathbb{R}$ first. By $\Omega(t) \ge \Omega(0)$ and $P_L(t) \le A_L$, $\Omega(t) - P_L(t) - \beta_{\mathrm{band}} \ge -C_{\mathrm{out}}$ everywhere, so the stopband sum is bounded below by $-C_{\mathrm{out}} \cdot \sup_{t\in\mathbb{R}} \sum_{m \in S, |t-m h_t| > \Delta} |\widehat{\chi_0}(t - m h_t)|^2 \cdot \|f\|_2^2$. Set $x_m := \frac{\delta}{2}(t - m h_t) = \frac{\delta t}{2} - m\pi$, which forms a lattice of spacing $\pi$ independent of $\delta$. For every $m$ with $|x_m| > a > \beta$, $|\widehat{\chi_0}(t - m h_t)|^2 \le \frac{(c_0\delta)^2}{x_m^2 - \beta^2}$. Enumerating the positive ($x_m > a$) and negative ($x_m < -a$) lattice points in increasing order of $|x_m|$ gives $|x_m| \ge a + k\pi$ ($k = 0, 1, 2, \dots$) on each side. Since $(u^2 - \beta^2)^{-1}$ is strictly decreasing on $(a, \infty)$,
$$\sum_{\substack{m \in \mathbb{Z} \\ |x_m| > a}} \frac{(c_0\delta)^2}{x_m^2 - \beta^2} \le 2(c_0\delta)^2 \sum_{k=0}^{\infty} \frac{1}{(a + k\pi)^2 - \beta^2} \le 2(c_0\delta)^2\left(\frac{1}{a^2 - \beta^2} + \int_0^\infty \frac{dx}{(a + \pi x)^2 - \beta^2}\right) = S_{\mathrm{lat}}(\beta, a),$$
using $\int_0^\infty \frac{dx}{(a + \pi x)^2 - \beta^2} = \frac{1}{2\pi\beta}\log\frac{a+\beta}{a-\beta}$. Finally, Laplace's method on $\int_0^1 I_0(\beta\sqrt{1-x^2})^2\,dx \sim \frac{e^{2\beta}}{4\sqrt{\pi}\beta^{3/2}}$ gives $(c_0\delta)^2 \sim 4\sqrt{\pi}\beta^{3/2}e^{-2\beta}$, establishing the $O(\beta^{1/2}e^{-2\beta})$ asymptotic. $\square$

### 1.1 Numerical Verification of $S_{\mathrm{lat}}(\beta, \kappa\beta)$ and $O(\log X)$ Global Scaling ([lattice_stopband_and_X32.json](../data/lattice_stopband_and_X32.json))

**Exactness & tightness of $S_{\mathrm{lat}}(\beta, 1.15\,\beta)$** ($\frac{4}{\sqrt{\pi}}\log\frac{2.15}{0.15} = 6.00856$):

| $\beta$ | $\Delta$ ($\delta=0.8$) | Empirical $\sup_t \sum_{|t-t_m|>\Delta} |\widehat{\chi_0}|^2$ | Proved $S_{\mathrm{lat}}(\beta, 1.15\beta)$ | Ratio `ub / emp` | Ratio `S_lat / asymp` |
|---:|---:|---:|---:|---:|---:|
| 8 | 23.00 | `1.855e-06` | `3.508e-06` | `1.89` | `1.834` |
| 10 | 28.75 | `2.490e-08` | `6.558e-08` | `2.63` | `1.675` |
| 12 | 34.50 | `5.735e-10` | `1.231e-09` | `2.15` | `1.566` |
| 14 | 40.25 | `9.942e-12` | `2.312e-11` | `2.33` | `1.487` |
| 16 | 46.00 | `1.708e-13` | `4.346e-13` | `2.54` | `1.428` |
| 20 | 57.50 | `7.225e-17` | `1.534e-16` | `2.12` | `1.344` |
| 24 | 69.00 | `2.379e-20` | `5.402e-20` | `2.27` | `1.288` |
| 30 | 86.25 | `1.925e-25` | `3.547e-25` | `1.84` | `1.231` |

**$O(\log X)$ global stopband scaling with $\beta(X) = \log X + 6$, $\kappa = 1.15$ (independent of $M \sim \delta e^{\sqrt{X}}$):**

| $X = e^{2L}$ | $A_L$ | $\beta = \log X + 6$ | Log 31 conservative $\beta$ | $\Delta$ ($\delta=0.8$) | $\Delta / (8X)$ | Aggregate $E_{\mathrm{stop}}^{\mathrm{lat}}(X)$ |
|---:|---:|---:|---:|---:|---:|---:|
| 16 | 9.94 | 8.77 | 11.55 | 25.22 | `1.97e-01` | `1.20e-05` |
| 32 | 17.87 | 9.47 | 13.76 | 27.21 | `1.06e-01` | `4.53e-06` |
| 64 | 26.50 | 10.16 | 16.32 | 29.21 | `5.70e-02` | `1.55e-06` |
| 128 | 40.22 | 10.85 | 19.36 | 31.20 | `3.05e-02` | `5.53e-07` |
| 1024 | 128 | 12.93 | 33.86 | 37.18 | `4.54e-03` | `2.59e-08` |
| $10^6$ | 4000 | 19.82 | 531.63 | 56.97 | `7.12e-06` | `8.87e-13` |
| $10^{12}$ | $4\times 10^6$ | **33.63** | $500{,}059$ | **96.69** | `1.21e-11` | **`1.03e-21`** |

---

## 2. Exact Three-Way Error Separation and Narrower-Window $X = 32$ Diagnostic

Writing $\beta_{\mathrm{band}} := \min_{m \in S_+} \beta_m$, the assembled continuum band inequality splits cleanly into **three independent quantities**:
$$\frac{1}{2\pi}\int_{\mathbb{R}} \mathcal{W}(t)\big(\Omega(t) - P_L(t) - \beta_{\mathrm{band}}\big)|\widehat{f}(t)|^2\,dt \ge -\Big(\underbrace{E_{\mathrm{stop}}^{\mathrm{lat}}}_{\textbf{(Q1)}} + \underbrace{E_{\mathrm{comp}}}_{\textbf{(Q2)}} + \underbrace{E_{\mathrm{in}}}_{\textbf{(Q3)}}\Big)\|f\|_2^2,$$
where:
- **(Q1) Aggregate lattice stopband leakage:** $E_{\mathrm{stop}}^{\mathrm{lat}} := (A_L + \beta_{\mathrm{band}} - \Omega(0))\,S_{\mathrm{lat}}(\beta, \frac{\delta\Delta}{2})$ — **completely independent of $M$**.
- **(Q2) Finite Legendre compression & enclosure error:** $E_{\mathrm{comp}} := 2\sum_{m \in S_+} \max\!\big(c_{\mathrm{err}, m} + r_m,\; \eta_{\mathrm{tail}, m}(V_N^\perp)\big)$ — purely numerical/truncation artifact (decays super-exponentially in $N$ and precision $B$, $\sim 10^{-29}$).
- **(Q3) Actual in-band regularization floor:** $E_{\mathrm{in}} := 2\sum_{m \in S_+} \eta_{\mathrm{shift}, m}$, where $W_m^{\mathrm{fin}}(\beta_m + \gamma) + \eta_{\mathrm{shift}, m} I_N \ge 0$ bounds the actual in-band quadratic form.

### Narrower-Window $X = 32$ Mechanism & Eigenvector Diagnostic ([X32_inband_mechanism.json](../data/X32_inband_mechanism.json))

| $\delta$ | $\beta$ | $\Delta$ ($\kappa=1.15$) | $N$ | (Q1) $E_{\mathrm{stop}}^{\mathrm{lat}}$ | (Q2) $\eta_{\mathrm{comp}}$ | (Q3) worst $\lambda_{\min}(W_m^{\mathrm{fin}}(0))$ ($t_m \ge 240$) | (Q3) $\min_{t_m \ge 240} \beta_m$ (at matched $\eta_{\mathrm{in}} = E_{\mathrm{stop}}^{\mathrm{lat}}/100$) | Worst eigenvector peak $s_{\mathrm{pk}}$ ($t_{\mathrm{pk}}$) & outer fraction $|s| > 0.7\Delta$ |
|---:|---:|---:|---:|---:|---:|---:|---:|---|
| 0.4 | 10 | 57.5 | 220 | `1.59e-06` | `4.2e-88` | `-7.84e-10` | **+0.195** (onset `235.6`) | `s=+57.0` (`t=371.2`), **`97%` at edge** |
| 0.4 | 12 | 69.0 | 260 | `2.98e-08` | `1.5e-101` | `-2.57e-11` | **+0.126** (onset `251.3`) | `s=-52.0` (`t=199.3`), **`89%` at edge** |
| 0.5 | 10 | 46.0 | 185 | `1.59e-06` | `2.2e-81` | `-2.70e-09` | **+0.133** (onset `238.8`) | `s=+45.4` (`t=296.7`), **`96%` at edge** |
| 0.5 | 12 | 55.2 | 215 | `2.98e-08` | `2.3e-89` | `-2.12e-11` | **+0.113** (onset `238.8`) | `s=-55.0` (`t=296.8`), **`97%` at edge** |
| **0.5** | **14** | **64.4** | **245** | **`5.61e-10`** | **`1.7e-97`** | **`-6.58e-13`** | **+0.085** (onset `251.3`, `+0.049` at `1e-12`) | `s=-64.0` (`t=199.8`), **`94%` at edge** |
| 0.6 | 12 | 46.0 | 180 | `2.98e-08` | `8.4e-75` | `-1.68e-11` | **+0.041** (onset `240.9`) | `s=+39.6` (`t=416.6`), **`91%` at edge** |
| 0.8 | 14 | 40.2 | 160 | `5.61e-10` | `3.3e-68` | `-2.83e-09` | `-0.089` (no onset) | `s=+6.4` (`t=297.0`), **`0%` at edge (interior peak!)** |

**Two sharp structural insights from the table:**
1. **Why small $\delta$ ($\le 0.5$) is essential for narrower $\beta = O(\log X)$ windows:** Reducing $\beta$ from $24$ to $14$ at fixed $\delta = 0.8$ shrinks the main-lobe width $\sigma_s = 2\sqrt{\beta}/\delta$ from $12.25$ down to $9.35$, allowing an **interior** mode (`s = +6.4`, `out0.7D = 0%`) to localize onto the prime peak at $t = 297.0$ and turn $\beta_m$ negative (`-0.089`). Reducing $\delta$ to $0.5$ restores $\sigma_s = 14.97$ (keeping $L' = L + \delta/2$ close to $L$), completely averaging out the $t = 297.0$ peak and yielding large positive margins (`+0.085` to `+0.195`) even at $\beta = 10$–$14$.
2. **Boundary-slice origin of $\eta_{\mathrm{in}, m}$:** For every successful small-$\delta$ configuration, **$89\%$–$97\%$ of the tiny negative in-band eigenvalue sits right on the hard truncation boundary $|s| \approx \Delta$** (where $\mathbf{1}_{|s| \le \Delta}$ slices a prime peak without its compensating positive valley just outside $\Delta$). Its magnitude is $600\times$–$1400\times$ smaller than $E_{\mathrm{stop}}^{\mathrm{lat}}$ for a single band, which makes finite-band certification easy, while highlighting the exact analytic requirement for the global exhaustion (Section 4).

---

## 3. Theorem 11: Audited Continuum Intermediate-Band Positivity on $X = 32$, $[280, 380]$

#### Theorem 11 (Unconditional Audited Continuum Intermediate-Band Certificate on $X = 32$, $[280, 380]$)
*Let $X = 32$ ($2L = \log 32 = 3.4657359028\dots$, prime comb of all $17$ prime powers $n < 32$, $A_L = 17.87398359\dots$, $\|P_L\|_{L^2(-L,L)} = 5.801$, $T_{\mathrm{quad}} = 2076.3$, Zhu $T_1 = 3.64 \times 10^8$), and let $\chi_0$ be the normalized pure Kaiser tight-frame window on $[-1/4, 1/4]$ with $\delta = 1/2$, $\beta = 14$, step $h_t = 4\pi = 12.5663706144\dots$, cutoff $\Delta_{\mathrm{int}} = 65$, and assembled weight*
$$\mathcal{W}(t) := \sum_{m=20}^{33}\Big(|\widehat{\chi_0}(t - m h_t)|^2 + |\widehat{\chi_0}(t + m h_t)|^2\Big) \qquad (M = 14\text{ positive bands},\; t_m \in [251.33, 414.69]).$$
*Then, certified unconditionally with zero floating-point allowances ([certified_gabor_band_X32.json](../data/certified_gabor_band_X32.json)):*
1. *(Exact global tight frame & gapless coverage)* $0 \le \mathcal{W}(t) \le 1$ for every $t \in \mathbb{R}$, and $1 - 1.2158 \times 10^{-4} \le \mathcal{W}(t) \le 1$ for every $t \in [280, 380] \cup [-380, -280]$.
2. *(Assembled continuum positivity with strict 3-way error budget)* For **every complex-valued** $f \in L^2(-\tfrac12\log 32, \tfrac12\log 32)$,
   $$\frac{1}{2\pi}\int_{\mathbb{R}} \mathcal{W}(t)\big(\Omega(t) - P_L(t)\big)|\widehat{f}(t)|^2\,dt \ge 0.0971\,\frac{1}{2\pi}\int_{\mathbb{R}} \mathcal{W}(t)|\widehat{f}(t)|^2\,dt - \Big(E_{\mathrm{stop}}^{\mathrm{lat}} + E_{\mathrm{comp}} + E_{\mathrm{in}}\Big)\|f\|_2^2,$$
   where:
   - **(Q1) Aggregate lattice stopband leakage (Theorem 10, independent of $M$):** $E_{\mathrm{stop}}^{\mathrm{lat}} \le 5.18004 \times 10^{-10}$ ($S_{\mathrm{lat}} \le 2.2191 \times 10^{-11}$; $4.65\times$ tighter than band-by-band stopband sum $2.41 \times 10^{-9}$),
   - **(Q2) Finite Legendre compression & enclosure error ($N = 245$, `dps = 56`, `B = 160`):** $E_{\mathrm{comp}} \le 1.6734 \times 10^{-29}$ ($\delta_{\mathrm{pass}}^2 \le 3.0418 \times 10^{-102}$, $e_Q \le 2.155 \times 10^{-33}$, $c_{\mathrm{err}} \le 6.2 \times 10^{-31}$, exact residuals $r \le 1.136 \times 10^{-46}$),
   - **(Q3) Actual in-band regularization floor (across $28$ signed bands):** $E_{\mathrm{in}} \le 4.7602 \times 10^{-10}$,
   - **Certified total error budget:** $E_{\mathrm{tot}} = Q1 + Q2 + Q3 \le 9.94024 \times 10^{-10}$.
3. *(Strictly positive assembled symbol $7.4\times$ below $T_{\mathrm{quad}}$ and $1.3 \times 10^6\times$ below Zhu $T_1$)* Inside the full Weil form $Q(f, f)$, $\widetilde{\Psi}_{\mathrm{band}}(t) := (1 - \mathcal{W}(t))(\Omega(t) - P_L(t)) + 0.0971\,\mathcal{W}(t)$ satisfies
   $$\widetilde{\Psi}_{\mathrm{band}}(t) \ge 0.0953767 > 0 \qquad \textbf{for EVERY } t \in [280, 380] \cup [-380, -280].$$
4. *(Certified Theorem 8 prime-compression constants)* Every band $m \in \{20, \dots, 33\}$ independently satisfies $\Lambda_m \in [3.6102, 4.0633] < \Omega(t_m)$ ($\min_m(\Omega(t_m) - \Lambda_m) = +0.02037$, $\max_m = +0.1708$, vs $\|P_L\| = 5.801$ and $A_L = 17.874$).

### 3.1 Side-by-Side Comparison of Certified Intermediate Bands ($X = 16$ vs $X = 32$)

| Quantity | Certified $X = 16$ ([Theorem 9](../data/certified_gabor_band_X16.json)) | Certified $X = 32$ ([Theorem 11](../data/certified_gabor_band_X32.json)) |
|---|---:|---:|
| Window $2L = \log X$ ($A_L$, $\|P_L\|$) | `2.7726` (`9.944`, `3.633`) | `3.4657` (`17.874`, `5.801`) |
| Covered interval $[T_{\mathrm{lo}}, T_{\mathrm{hi}}]$ vs $T_{\mathrm{quad}}$ / Zhu $T_1$ | `[150, 300]` vs `237.7` / `1.31e5` | **`[280, 380]`** vs `2076.3` / `3.64e8` (**$7.4\times$ below $T_{\mathrm{quad}}$**) |
| Tight frame $(\delta, \beta, h_t, \Delta_{\mathrm{int}})$ | `(4/5, 24, 5π/2, 61)` | `(1/2, 14, 4π, 65)` |
| Bands $M$ ($2M$ signed) & Legendres $N$ | `27` (`54`), `N = 185` | `14` (`28`), `N = 245` |
| Gapless coverage $\varepsilon_{\mathrm{flat}}$ on $[T_{\mathrm{lo}}, T_{\mathrm{hi}}]$ | `2.9601e-04` | `1.2158e-04` |
| Certified $\beta_{\mathrm{band}} \implies$ residual $\widetilde{\Psi}_{\mathrm{band}}(t) \ge$ | `+0.0489` $\implies$ **`+0.0468812`** | `+0.0971` $\implies$ **`+0.0953767`** |
| **(Q1) Lattice stopband $E_{\mathrm{stop}}^{\mathrm{lat}}$ (indep. of $M$)** | **`3.006e-18`** ($17.0\times$ below band-by-band) | **`5.180e-10`** ($4.65\times$ below band-by-band) |
| **(Q2) Legendre compression & enclosure $E_{\mathrm{comp}}$** | **`9.273e-29`** | **`1.673e-29`** |
| **(Q3) Actual in-band shift $E_{\mathrm{in}}$ ($2M$ bands)** | **`9.207e-11`** | **`4.760e-10`** |
| **Certified Total Error Budget $E_{\mathrm{tot}} = Q1 + Q2 + Q3$** | **`9.207e-11`** | **`9.940e-10`** |

### 3.2 All 14 Certified Bands of $X = 32$ ($m = 20 \dots 33$)

| $m$ | Center $t_m$ | $\Omega(t_m)$ | Certified $\beta_m$ | Certified $\Lambda_m$ | $\Omega(t_m) - \Lambda_m$ | Q3 $\eta_{\mathrm{in}, m}$ | Q2 $\eta_{\mathrm{comp}, m}$ | Exact $r$ |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 20 | 251.33 | 3.689 | **+0.0971** | 3.6102 | +0.0787 | `1.829e-11` | `5.792e-31` | `9.370e-47` |
| 21 | 263.89 | 3.738 | **+0.1337** | 3.7173 | +0.0204 | `1.889e-11` | `5.985e-31` | `9.506e-47` |
| 22 | 276.46 | 3.784 | **+0.1288** | 3.7333 | +0.0509 | `1.688e-11` | `5.959e-31` | `1.110e-46` |
| 23 | 289.03 | 3.829 | **+0.1214** | 3.7443 | +0.0843 | `1.581e-11` | `5.920e-31` | `9.216e-47` |
| 24 | 301.59 | 3.871 | **+0.1212** | 3.7449 | +0.1263 | `1.574e-11` | `5.919e-31` | `1.016e-46` |
| 25 | 314.16 | 3.912 | **+0.1259** | 3.7412 | +0.1708 | `1.660e-11` | `5.944e-31` | `9.810e-47` |
| 26 | 326.73 | 3.951 | **+0.1256** | 3.8724 | +0.0788 | `1.724e-11` | `5.942e-31` | `1.007e-46` |
| 27 | 339.29 | 3.989 | **+0.1381** | 3.9097 | +0.0793 | `1.788e-11` | `6.008e-31` | `9.700e-47` |
| 28 | 351.86 | 4.025 | **+0.1636** | 3.9164 | +0.1090 | `1.585e-11` | `6.143e-31` | `1.022e-46` |
| 29 | 364.42 | 4.060 | **+0.1622** | 3.9919 | +0.0685 | `1.676e-11` | `6.135e-31` | `9.829e-47` |
| 30 | 376.99 | 4.094 | **+0.1412** | 4.0442 | +0.0501 | `1.774e-11` | `6.025e-31` | `9.841e-47` |
| 31 | 389.56 | 4.127 | **+0.1302** | 4.0571 | +0.0700 | `1.701e-11` | `5.966e-31` | `1.014e-46` |
| 32 | 402.12 | 4.159 | **+0.1297** | 4.0606 | +0.0983 | `1.702e-11` | `5.964e-31` | `1.121e-46` |
| 33 | 414.69 | 4.190 | **+0.1305** | 4.0633 | +0.1264 | `1.630e-11` | `5.968e-31` | `1.136e-46` |

---

## 4. Sharpened Global Status

Theorem 10 sharpens **Hinge A** of the global exhaustion route significantly while leaving the overarching global status unchanged:
- **What Theorem 10 resolves:** Aggregate stopband leakage **(Q1)** no longer grows with the band count $M \sim \delta e^{\sqrt{X}}$, so $\beta = O(\log X)$ (and narrow bandwidth $\Delta = O(\log X)$) suffices for $E_{\mathrm{stop}}^{\mathrm{lat}}(X) \to 0$.
- **What remains open for global exhaustion ($L_j \to \infty$) into Theorem 6:**
  1. **Hinge A (Uniform intermediate-band in-band control):** An unconditional analytic proof controlling the actual in-band quadratic form across all $t_m \in [T_0(X), T_{\mathrm{quad}}(X)]$ with a vanishing aggregate in-band floor **(Q3)** — specifically, because any unlocalized floor $\eta_{\mathrm{in}, m}\|f\|_2^2$ still sums to $2\sum_m \eta_{\mathrm{in}, m}$ over $M \sim e^{\sqrt{X}}$ bands, an $O(\log X)$-parameter global proof needs either (i) a **frequency-localized** in-band floor $\eta_{\mathrm{in}, m}\int_{|t-t_m|\le \Delta'} |\widehat{f}(t)|^2 dt$ (which overlaps only $O(\Delta'/h_t) = O(\log X)$ times per frequency, eliminating $M$ from Q3 just as Theorem 10 eliminated $M$ from Q1!), or (ii) a smooth in-band decomposition with $\eta_{\mathrm{in}, m} = 0$.
  2. **Hinge B (Growing low-frequency block):** A vanishing negative lower bound $Q_{\mathrm{lo}}|_{[-L_j, L_j]}(f, f) \ge -\eta_j^{\mathrm{lo}}\|f\|_2^2$ ($\eta_j^{\mathrm{lo}} \to 0$) on the low-frequency block $|t| \le T_0(X_j)$, including the rank-2 pole terms and the transition region $1 - \mathcal{W}(t)$.
  Once both hold along an exhaustion $L_j \to \infty$, [Theorem 6 (Log 29 §5.2)](29_audited_log8_log9_mollified_positivity_and_scaling_obstructions.md#L231-L243) unconditionally constructs the global self-adjoint dilation operator $H$ on $\mathcal{H}_Q \cong L^2(\sum m_\gamma \delta_\gamma)$.

---

## 5. Reproducibility Commands

```powershell
# 1. Verify exact lattice stopband bound (Theorem 10) and O(log X) scaling + X=32 probe
python scripts/verify_lattice_stopband_and_X32.py

# 2. X=32 narrower-window 3-way error separation & eigenvector boundary-slice diagnostic
python scripts/probe_X32_inband_mechanism.py

# 3. Audited continuum intermediate-band certificate on X = 32, [280, 380] (Theorem 11, zero float allowances)
python scripts/certify_gabor_band_X16.py --X 32 --delta_num 1 --delta_den 2 --beta 14 --Delta_int 65 --m1 20 --m2 33 --t_lo 280 --t_hi 380 --N 245 --n_pan_half 14 --dps 56 --bits 160 --workers 4 --inband_thr 1e-11 --out data/certified_gabor_band_X32.json
```
