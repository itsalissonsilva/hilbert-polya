# Research Log 31: Certified Continuum Intermediate-Band Assembly on $X = 16$, $[150, 300]$ (Theorem 9) and the Global Exhaustion Hinge

**Date:** 2026-12-02  
**Workspace:** `c:\Users\Lenovo\Downloads\hilbert-polya`  
**Follow-up to:** [Log 29](29_audited_log8_log9_mollified_positivity_and_scaling_obstructions.md), [Log 30](30_log11_certificate_and_intermediate_band_alignment.md)  
**Primary Artifacts:**
- Audited $X = 16$ intermediate-band certificate on $[150, 300]$: [certified_gabor_band_X16.json](../data/certified_gabor_band_X16.json) via [certify_gabor_band_X16.py](../scripts/certify_gabor_band_X16.py)
- Global $E_{\mathrm{tot}}(X)$ scaling & $X = 32$ tight-frame probe: [gabor_global_scaling.json](../data/gabor_global_scaling.json) via [analyze_gabor_global_scaling.py](../scripts/analyze_gabor_global_scaling.py)
- Design & refinement probes: [probe_tight_frame_gabor.py](../scripts/probe_tight_frame_gabor.py), [sweep_gabor_X16.py](../scripts/sweep_gabor_X16.py), [probe_gabor_refine.py](../scripts/probe_gabor_refine.py)

---

## Executive Summary

This log establishes the first **unconditional, fully audited continuum intermediate-band positivity theorem with a certified total error budget** (Theorem 9), directly demonstrating that localized prime quadratic-form compression can rigorously dominate $\Omega(t) - P_L(t)$ across a continuous frequency band containing severe pointwise prime peaks — without proving a pointwise cancellation bound for the prime sum — and pins down the exact scaling hinge for global exhaustion ($L_j \to \infty$):

1. **Distinction Between the Two Proved Results:**
   - **Proved local continuum positivity ([Theorem 7, Log 30](30_log11_certificate_and_intermediate_band_alignment.md#L44-L93)):** Certifies $Q(f, f) \ge 6.2961989 \times 10^{-49}\|f\|_2^2$ on the entire $\log 11 = 2.3979$ window (past Zhu's withdrawn $2.38$) without invoking RH.
   - **Proved continuum intermediate-band assembly (Theorem 9, below):** On the larger window $X = 16$ ($2L = \log 16 = 2.7726$, $A_L = 9.944$, $\|P_L\|_{L^2(-L,L)} = 3.633$, $T_{\mathrm{quad}} = 237.7$, Zhu $T_1 = 1.31 \times 10^5$), certifies across **all** real $t \in [150, 300]$ (and $[-300, -150]$) using an exact Poisson-summation Kaiser tight frame $\mathcal{W}(t)$ ($M = 27$ positive bands, $54$ signed bands) that for **every complex-valued** $f \in L^2(-\frac12\log 16, \frac12\log 16)$:
     $$\frac{1}{2\pi}\int_{\mathbb{R}} \mathcal{W}(t)\big(\Omega(t) - P_L(t)\big)|\widehat{f}(t)|^2\,dt \ge 0.0489\,\frac{1}{2\pi}\int_{\mathbb{R}} \mathcal{W}(t)|\widehat{f}(t)|^2\,dt - 9.20701 \times 10^{-11}\,\|f\|_2^2,$$
     with exact global non-overcounting $0 \le \mathcal{W}(t) \le 1$ on $\mathbb{R}$, analytic gapless coverage $1 - 2.9601 \times 10^{-4} \le \mathcal{W}(t) \le 1$ on $[150, 300]$, and strictly positive assembled residual symbol
     $$\widetilde{\Psi}_{\mathrm{band}}(t) := \big(1 - \mathcal{W}(t)\big)\big(\Omega(t) - P_L(t)\big) + 0.0489\,\mathcal{W}(t) \ge 0.0468812 > 0 \qquad \forall t \in [150, 300] \cup [-300, -150].$$
     This turns severe pointwise prime peaks inside $[150, 300]$ (e.g., $t = 281.03$, where $P_L = 5.483 > \Omega = 3.801$, and peaks up to $P_L = 7.85$ in $[200, 300]$) into a rigorously positive continuum lower bound with total error budget $E_{\mathrm{tot}} \le 9.20701 \times 10^{-11}$ and **zero floating-point allowances**.
2. **Global Exhaustion Hinge (Exact Scaling Analysis):**
   - For the global operator via [Theorem 6 (Log 29 §5.2)](29_audited_log8_log9_mollified_positivity_and_scaling_obstructions.md#L231-L243), one does **not** need a strictly positive $\kappa(L_j) \sim 10^{-(5.3 e^{2L_j}-10)}$; it suffices that the **total error budget** $E_{\mathrm{tot}}(L_j)$ and a **negative lower bound** $-\eta_j^{\mathrm{lo}}$ on the growing low-frequency block both vanish as $L_j \to \infty$.
   - Crucially, **driving $E_{\mathrm{tot}}(X) \to 0$ over the entire exponentially wide intermediate band $[8X, 2\pi e^{\|P_L\|}]$ is NOT blocked by the $e^{\sqrt{X}}$ band count:** choosing a uniform Kaiser parameter $\beta(X) = \frac12\|P_L\| + 2\log X + 4$ drives $E_{\mathrm{tot}}(X) = O(X^{-11/4}) \to 0$ ($1.25 \times 10^{-20}$ at $X = 10^6$, covering $10^{457}$ bands) while keeping $\Delta_{\mathrm{int}}(X)/T_0(X) \sim X^{-1/2} \to 0$.
   - The true global hinge therefore narrows to **two sharp analytic requirements**: (A) proving $\beta_m > 0$ uniformly across all bands in $[T_0(X), T_{\mathrm{quad}}(X)]$ without per-band numerical certification, and (B) proving a vanishing negative lower bound $Q_{\mathrm{lo}}|_{[-L_j, L_j]} \ge -\eta_j^{\mathrm{lo}}\|\cdot\|_2^2$ ($\eta_j^{\mathrm{lo}} \to 0$) on the growing low-frequency block $|t| \le T_0(X)$.

---

## 1. Exact Tight-Frame Band Assembly Mechanism

To certify the continuum compressed form across an entire continuous interval $[T_{\mathrm{lo}}, T_{\mathrm{hi}}]$ with zero gaps, zero overlap overcounting, and zero grid-discretization error, we combine four elementary exact identities:

### 1.1 Exact Compact-Support Poisson Summation Tight Frame
Fix rational $\delta > 0$, integer $\beta > 0$, and spacing $h_t := \frac{2\pi}{\delta}$. Define the pure Kaiser window on $[-\delta/2, \delta/2]$:
$$\chi_0(u) := c_0\,I_0\!\left(\beta\sqrt{1 - (2u/\delta)^2}\right)\mathbf{1}_{|u| \le \delta/2}, \qquad c_0 := \frac{1}{\delta\sqrt{\int_0^1 I_0(\beta\sqrt{1-x^2})^2\,dx}}.$$
1. **Closed-form elementary Fourier transform (zero Fourier quadrature needed):**
   $$\widehat{\chi_0}(s) = c_0\,\delta\,\frac{\sinh\!\sqrt{\beta^2 - (\delta s/2)^2}}{\sqrt{\beta^2 - (\delta s/2)^2}} \quad (|s| \le 2\beta/\delta), \qquad \widehat{\chi_0}(s) = c_0\,\delta\,\frac{\sin\!\sqrt{(\delta s/2)^2 - \beta^2}}{\sqrt{(\delta s/2)^2 - \beta^2}} \quad (|s| \ge 2\beta/\delta).$$
   Hence for every cutoff $\Delta_{\mathrm{int}} > \frac{2\beta}{\delta}$ and **every** $|s| \ge \Delta_{\mathrm{int}}$,
   $$|\widehat{\chi_0}(s)| \le \varepsilon_{\mathrm{stop}} := \frac{c_0\,\delta}{\sqrt{(\delta\Delta_{\mathrm{int}}/2)^2 - \beta^2}}.$$
2. **Exact global tight-frame identity (no overlap excess anywhere on $\mathbb{R}$):** Since $\chi_0$ is real, even, continuous, and supported in $[-\delta/2, \delta/2]$, its autocorrelation $\chi_0 * \chi_0$ has $\operatorname{supp}(\chi_0 * \chi_0) \subseteq [-\delta, \delta]$. Because $2\pi/h_t = \delta$, every nonzero harmonic $k \ne 0$ in Poisson summation satisfies $|2\pi k/h_t| \ge \delta$, hence $(\chi_0 * \chi_0)(2\pi k / h_t) = 0$ identically! Therefore, for **every** $t \in \mathbb{R}$,
   $$\sum_{m \in \mathbb{Z}} |\widehat{\chi_0}(t - m h_t)|^2 = \frac{2\pi}{h_t}\|\chi_0\|_2^2 = \delta \cdot c_0^2\,\delta\int_0^1 I_0\!\left(\beta\sqrt{1-x^2}\right)^2 dx = 1 \qquad \textbf{EXACTLY.}$$
   Setting $t_m := m h_t$ for integers $1 \le m_1 \le m \le m_2$ and defining
   $$\mathcal{W}(t) := \sum_{m=m_1}^{m_2} \Big(|\widehat{\chi_0}(t - t_m)|^2 + |\widehat{\chi_0}(t + t_m)|^2\Big),$$
   it follows unconditionally that **$0 \le \mathcal{W}(t) \le 1$ for every $t \in \mathbb{R}$**.
3. **Analytic gapless coverage on $[T_{\mathrm{lo}}, T_{\mathrm{hi}}]$:** Define the monotone non-increasing upper envelope $U(s) := \widehat{\chi_0}(s)^2$ ($0 \le s \le 2\beta/\delta$), $(c_0\delta)^2$ ($2\beta/\delta < s \le \Delta_{\mathrm{int}}$), and $(c_0\delta)^2 / ((\delta s/2)^2 - \beta^2)$ ($s > \Delta_{\mathrm{int}}$), so $|\widehat{\chi_0}(s)|^2 \le U(|s|)$ for all $s \in \mathbb{R}$. For every $t \in [T_{\mathrm{lo}}, T_{\mathrm{hi}}]$, $t - m h_t \ge T_{\mathrm{lo}} - m h_t$ ($m \le m_1 - 1$) and $m h_t - t \ge m h_t - T_{\mathrm{hi}}$ ($m \ge m_2 + 1$), giving an exact closed-form integral bound (via $\int_0^\infty \frac{dx}{(a + \pi x)^2 - \beta^2} = \frac{1}{2\pi\beta}\log\frac{a+\beta}{a-\beta}$) for $\varepsilon_{\mathrm{flat}}$ such that
   $$1 - \varepsilon_{\mathrm{flat}} \le \mathcal{W}(t) \le 1 \qquad \forall t \in [T_{\mathrm{lo}}, T_{\mathrm{hi}}] \cup [-T_{\mathrm{hi}}, -T_{\mathrm{lo}}].$$

### 1.2 Continuum Per-Band Operator Enclosure on $L^2(-L, L)$ (Zero Discretization Error)
For any $f \in L^2(-L, L)$ and band center $t_m$, set $h(u) := e^{-i t_m u} f(u) \in L^2(-L, L)$ ($\|h\|_2 = \|f\|_2$, $\widehat{h}(s) = \widehat{f}(s + t_m)$). By Parseval:
$$\frac{1}{2\pi}\int_{\mathbb{R}} |\widehat{\chi_0}(t - t_m)|^2 \big(\Omega(t) - P_L(t) - \beta_m\big)|\widehat{f}(t)|^2\,dt = \frac{1}{2\pi}\int_{\mathbb{R}} |\widehat{\chi_0}(s)|^2 \big(\Omega(t_m + s) - P_L(t_m + s) - \beta_m\big)|\widehat{h}(s)|^2\,ds.$$

1. **Exact archimedean monotonicity:** Since $\Omega'(t) = \sum_{n=0}^\infty \frac{t/2}{((n+\frac14)^2 + t^2/4)^2} > 0$ for all $t > 0$ and $\Omega(-t) = \Omega(t)$, we have $\Omega(t) \ge \Omega(0) > -5.373$ for every $t \in \mathbb{R}$.
2. **Infinite stopband tail ($|s| > \Delta_{\mathrm{int}}$):** Since $\Omega(t_m + s) - P_L(t_m + s) - \beta_m \ge -(A_L + \beta_m - \Omega(0)) =: -C_{\mathrm{out}, m}$ and $|\widehat{\chi_0}(s)|^2 \le \varepsilon_{\mathrm{stop}}^2$ for all $|s| > \Delta_{\mathrm{int}}$,
   $$\frac{1}{2\pi}\int_{|s| > \Delta_{\mathrm{int}}} |\widehat{\chi_0}(s)|^2 \big(\Omega(t_m + s) - P_L(t_m + s) - \beta_m\big)|\widehat{h}(s)|^2\,ds \ge -C_{\mathrm{out}, m}\,\varepsilon_{\mathrm{stop}}^2\,\|h\|_2^2.$$
3. **Passband/transition split on $V_N \oplus V_N^\perp$ via Young's inequality:** Decompose $h = h_0 + h_1$ where $V_N = \operatorname{span}\{e_0, \dots, e_{N-1}\}$ is spanned by the orthonormal Legendre polynomials on $[-L, L]$. For $|s| \le \Delta_{\mathrm{int}}$, let $w_m(s) := \Omega(t_m + s) - P_L(t_m + s) - \beta_m$ with $|w_m(s)| \le M_{\mathrm{in}, m} := \max(|\Omega(t_m+\Delta_{\mathrm{int}})|, |\Omega(t_m-\Delta_{\mathrm{int}})|) + A_L + |\beta_m|$. For every $\gamma > 0$, pointwise $w|a + b|^2 \ge (w - \gamma)|a|^2 - (M_{\mathrm{in}} + M_{\mathrm{in}}^2/\gamma)|b|^2$ integrates to
   $$\frac{1}{2\pi}\int_{|s| \le \Delta_{\mathrm{int}}} |\widehat{\chi_0}(s)|^2 w_m(s)|\widehat{h}(s)|^2\,ds \ge \langle W_m^{\mathrm{fin}}(\beta_m + \gamma) h_0, h_0\rangle - \eta_{\mathrm{tail}, m}\,\|h_1\|_2^2,$$
   where $\eta_{\mathrm{tail}, m} := (M_{\mathrm{in}, m} + M_{\mathrm{in}, m}^2/\gamma)\,\delta_{\mathrm{pass}}(N)^2$ and
   $$\delta_{\mathrm{pass}}(N)^2 := \frac{\Delta_{\mathrm{int}}}{\pi}\,\widehat{\chi_0}(0)^2 \sum_{n=N}^\infty 2L(2n+1)\left(\frac{(L\Delta_{\mathrm{int}})^n}{(2n+1)!!}\right)^2$$
   decays super-exponentially once $N > e L \Delta_{\mathrm{int}}/2$ ($\delta_{\mathrm{pass}}(185)^2 \le 8.901 \times 10^{-79}$!).
4. **Real-symmetric unitary reduction:** Switching from $\{e_k\}$ to the unitarily equivalent orthonormal basis $\tilde{e}_k := i^k e_k$ eliminates every complex phase: $\widehat{\tilde{e}_k}(s) = \sqrt{2L(2k+1)}\,j_k(Ls) =: v_k(s) \in \mathbb{R}$ for all $k$ and all real $s$. Hence $W_m^{\mathrm{fin}}(\tilde{\beta})$ is **purely real symmetric**, allowing direct certification via our bit-for-bit exact integer BLAS `exact_matmul_int`, fixed-point Cholesky `cholesky_fixed_fast`, and exact integer residual `exact_llT_residual_inf` (and identical real-symmetric certification of the Theorem 8 prime-compression constant $\Lambda_m$).
5. **Two-step Binet strip analyticity for ATAP Theorem 19.3:** For every panel $[a, b] \subset [-\Delta_{\mathrm{int}}, \Delta_{\mathrm{int}}]$ and $t_m \ge 125.66$, $\operatorname{Re}(t_m + z) \ge 64$ on the Bernstein ellipse of semi-minor axis $y_{\max} = 2.0$. Shifting digamma twice via $\psi(w) = \psi(w + 2) - \frac{1}{w} - \frac{1}{w+1}$ gives $\operatorname{Re}(w_\pm + 2) \ge \frac54 > 1$ and $|\operatorname{Im}(w_\pm)| \ge 30$, proving holomorphy on $|\operatorname{Im} z| \le 2.0$ with an explicit elementary modulus bound and $|\widehat{\chi_0}(z)| \le \widehat{\chi_0}(0)e^{\frac{\delta}{2}|y|}$ (since $\chi_0 \ge 0$).

---

## 2. Theorem 9: Audited Continuum Intermediate-Band Positivity on $X = 16$, $[150, 300]$

#### Theorem 9 (Unconditional Audited Continuum Intermediate-Band Certificate on $X = 16$, $[150, 300]$)
*Let $X = 16$ ($2L = \log 16 = 2.77258872224\dots$, prime comb $n \in \{2,3,4,5,7,8,9,11,13\}$, $A_L = 9.943768796\dots$), and let $\chi_0$ be the normalized pure Kaiser tight-frame window on $[-2/5, 2/5]$ with $\delta = 4/5$, $\beta = 24$, step $h_t = 5\pi/2 = 7.85398163397\dots$, and assembled band weight*
$$\mathcal{W}(t) := \sum_{m=16}^{42} \Big(|\widehat{\chi_0}(t - m h_t)|^2 + |\widehat{\chi_0}(t + m h_t)|^2\Big) \qquad (M = 27\text{ positive bands},\; t_m \in [125.664, 329.867]).$$
*Then:*
1. *(Exact global non-overcounting & gapless coverage)* $0 \le \mathcal{W}(t) \le 1$ for every $t \in \mathbb{R}$, and $1 - 2.9601 \times 10^{-4} \le \mathcal{W}(t) \le 1$ for every $t \in [150, 300] \cup [-300, -150]$.
2. *(Assembled continuum band positivity with certified total error budget)* For **every complex-valued** $f \in L^2(-\tfrac12\log 16, \tfrac12\log 16)$,
   $$\frac{1}{2\pi}\int_{\mathbb{R}} \mathcal{W}(t)\big(\Omega(t) - P_L(t)\big)|\widehat{f}(t)|^2\,dt \ge 0.0489\,\frac{1}{2\pi}\int_{\mathbb{R}} \mathcal{W}(t)|\widehat{f}(t)|^2\,dt - 9.20701 \times 10^{-11}\,\|f\|_2^2.$$
3. *(Full Weil form reduction across $[150, 300]$)* Consequently, for every complex $f \in L^2(-\tfrac12\log 16, \tfrac12\log 16)$,
   $$Q(f, f) \ge \pm 2(\mathrm{pole})^2 + \frac{1}{2\pi}\int_{\mathbb{R}} \widetilde{\Psi}_{\mathrm{band}}(t)\,|\widehat{f}(t)|^2\,dt - 9.20701 \times 10^{-11}\,\|f\|_2^2,$$
   where $\widetilde{\Psi}_{\mathrm{band}}(t) := (1 - \mathcal{W}(t))(\Omega(t) - P_L(t)) + 0.0489\,\mathcal{W}(t)$ satisfies
   $$\widetilde{\Psi}_{\mathrm{band}}(t) \ge 0.0468812 > 0 \qquad \textbf{for EVERY } t \in [150, 300] \cup [-300, -150],$$
   *even directly on top of pointwise prime peaks inside $[150, 300]$ where $P_L(t) > \Omega(t)$ (e.g. $P_L(281.03) = 5.483 > \Omega(281.03) = 3.801$).*
4. *(Certified Theorem 8 prime-compression constants)* Every band $m \in \{16, \dots, 42\}$ independently satisfies the continuum prime-compression inequality
   $$\frac{1}{2\pi}\int_{\mathbb{R}} |\widehat{\chi_0}(t - t_m)|^2 P_L(t)\,|\widehat{f}(t)|^2\,dt \le \Lambda_m\,\frac{1}{2\pi}\int_{\mathbb{R}} |\widehat{\chi_0}(t - t_m)|^2 |\widehat{f}(t)|^2\,dt + \eta_m^{\mathrm{prime}}\|f\|_2^2$$
   with $\Lambda_m \in [2.9278, 3.4251] < \Omega(t_m)$ ($\min_m(\Omega(t_m) - \Lambda_m) = +0.01871$, $\max_m(\Omega(t_m) - \Lambda_m) = +0.6895$, vs $\|P_L\|_{L^2(-L,L)} = 3.633$, $M_{L,\delta}^{\mathrm{Schur}} = 5.462$, $A_L = 9.944$) and total prime-compression error $2\sum_{m=16}^{42} \eta_m^{\mathrm{prime}} \le 9.089 \times 10^{-11}$.

### 2.1 Complete Global Error-Budget Audit ([certified_gabor_band_X16.json](../data/certified_gabor_band_X16.json))

| Component | Certified Bound | Proof Mechanism |
|---|---|---|
| Tight-frame normalization $c_0$ | `1.35334953226e-9` (width $< 10^{-55}$) | 4-panel GL ($n = 72$), ATAP Thm. 19.3 ($\rho = 3$), self-contained `iv_i0` |
| Global overlap upper bound $\sup_{t \in \mathbb{R}} \mathcal{W}(t)$ | `1` (exact) | Compact-support Poisson summation ($\operatorname{supp}(\chi_0 * \chi_0) \subseteq [-\delta, \delta]$, $2\pi/h_t = \delta$) |
| Coverage gap $\sup_{t \in [150, 300]}(1 - \mathcal{W}(t))$ | `2.9601e-4` | Monotone Kaiser envelope + closed-form `log` integral tail bound |
| Analytic stopband $|\widehat{\chi_0}(s)|$ ($|s| \ge 61$) | `2.4606e-10` | Closed-form $\frac{c_0\delta}{\sqrt{(\delta\cdot 61/2)^2 - 24^2}} = \frac{c_0\delta}{4.4}$ |
| $V_N^\perp$ Bessel tail $\delta_{\mathrm{pass}}(185)^2$ | `8.9006e-79` | Robbins Stirling + `mp.iv` geometric tail ($\eta_{\mathrm{tail}} \le 1.6 \times 10^{-72}$ with $\gamma = 10^{-4}$) |
| Quadrature error $e_Q$ ($24$ panels, $K = 1632$) | `6.9454e-33` | Corrected ATAP Thm. 19.3 ($y_{\max} = 2.0$, two-step Binet shift, `max_n_gl = 68`) |
| Shared Bessel ball width (`2^-160` ulp) & Gram error | `max_j_ulp = 4`, `G_c_err = 1.285e-30` | Zero-wrapping 3-zone Lyapunov/Green certifier (`dps = 56`, `B = 160`) |
| Per-band matrix enclosure $c_{\mathrm{err}}$ & exact residual $r$ | $c_{\mathrm{err}} \le 1.4 \times 10^{-30}$, $r \le 7.52 \times 10^{-47}$ | Bit-for-bit exact 18-bit chunked BLAS + exact integer `LL^T` residual |
| Per-band stopband floor $C_{\mathrm{out}, m}\varepsilon_{\mathrm{stop}}^2$ | $\le 9.8 \times 10^{-19}$ | $\Omega(t) \ge \Omega(0) > -5.373$ (1-line monotonicity) + $|P_L| \le A_L$ |
| Per-band finite regularization $\eta_{0, m}$ | $1.49 \times 10^{-12}$ to $1.90 \times 10^{-12}$ | Adaptive certified shift + $c_{\mathrm{err}} + r$ (tightly maximizing $\beta_m$) |
| **Certified Total Error Budget $E_{\mathrm{tot}} = 2\sum_{m=16}^{42} \eta_m$** | **`9.20701e-11`** | Summed across **all $54$ signed bands** ($\pm t_m$); zero float allowances |
| **Certified Assembled Margin on $[150, 300]$** | $\beta_{\mathrm{band}} = +0.0489 \implies \widetilde{\Psi}_{\mathrm{band}}(t) \ge \mathbf{+0.0468812}$ | $\beta_{\mathrm{band}}(1 - \varepsilon_{\mathrm{flat}}) - \varepsilon_{\mathrm{flat}}(A_L - \Omega(150))$ |

*(Note on $\eta_{0, m}$: Pushing each band's $\beta_m$ tightly against the `1e-12` float64 threshold set $\eta_{0, m} \approx 1.7 \times 10^{-12}$ uniformly; as confirmed in our diagnostic, bands $m \ge 17$ actually have $\eta_{0, m} \le 2 \times 10^{-15}$ at $\beta_m = 0.05$, while only the lowest padding band $m = 16$ at $t_{16} = 125.66$ genuinely sees a $-9.5 \times 10^{-13}$ lower-tail mode reaching toward $t = 93.4$.)*

### 2.2 Per-Band Certified Table ($m = 16 \dots 42$, $X = 16$)

| $m$ | Center $t_m$ | $\Omega(t_m)$ | Certified $\beta_m$ | Certified $\Lambda_m$ | $\Omega(t_m) - \Lambda_m$ | Certified $\eta_m$ | Exact Residual $r$ |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 16 | 125.66 | 2.996 | **+0.0489** | 2.9278 | +0.0679 | `1.816e-12` | `6.048e-47` |
| 17 | 133.52 | 3.056 | **+0.1021** | 3.0368 | +0.0196 | `1.528e-12` | `6.320e-47` |
| 18 | 141.37 | 3.114 | **+0.1475** | 3.0948 | +0.0187 | `1.607e-12` | `5.902e-47` |
| 19 | 149.23 | 3.168 | **+0.1465** | 3.1315 | +0.0361 | `1.769e-12` | `5.610e-47` |
| 20 | 157.08 | 3.219 | **+0.1330** | 3.1617 | +0.0572 | `1.790e-12` | `6.644e-47` |
| 21 | 164.93 | 3.268 | **+0.1250** | 3.1719 | +0.0958 | `1.741e-12` | `5.862e-47` |
| 22 | 172.79 | 3.314 | **+0.1256** | 3.1738 | +0.1404 | `1.756e-12` | `5.744e-47` |
| 23 | 180.64 | 3.359 | **+0.1478** | 3.1612 | +0.1974 | `1.743e-12` | `6.918e-47` |
| 24 | 188.50 | 3.401 | **+0.1641** | 3.1458 | +0.2554 | `1.641e-12` | `5.492e-47` |
| 25 | 196.35 | 3.442 | **+0.1796** | 3.1298 | +0.3122 | `1.639e-12` | `6.328e-47` |
| 26 | 204.20 | 3.481 | **+0.2149** | 3.0965 | +0.3847 | `1.800e-12` | `6.825e-47` |
| 27 | 212.06 | 3.519 | **+0.3073** | 3.0108 | +0.5082 | `1.815e-12` | `5.904e-47` |
| 28 | 219.91 | 3.555 | **+0.5341** | 2.9606 | +0.5947 | `1.891e-12` | `6.167e-47` |
| 29 | 227.77 | 3.590 | **+0.6338** | 2.9757 | +0.6147 | `1.676e-12` | `6.576e-47` |
| 30 | 235.62 | 3.624 | **+0.6183** | 3.1677 | +0.4566 | `1.900e-12` | `5.318e-47` |
| 31 | 243.47 | 3.657 | **+0.4879** | 3.3062 | +0.3509 | `1.789e-12` | `6.781e-47` |
| 32 | 251.33 | 3.689 | **+0.4335** | 3.3625 | +0.3264 | `1.706e-12` | `6.111e-47` |
| 33 | 259.18 | 3.720 | **+0.4022** | 3.3953 | +0.3244 | `1.656e-12` | `7.334e-47` |
| 34 | 267.04 | 3.750 | **+0.3820** | 3.4167 | +0.3328 | `1.567e-12` | `6.968e-47` |
| 35 | 274.89 | 3.778 | **+0.3747** | 3.4241 | +0.3544 | `1.489e-12` | `6.086e-47` |
| 36 | 282.74 | 3.807 | **+0.3739** | 3.4251 | +0.3816 | `1.527e-12` | `7.405e-47` |
| 37 | 290.60 | 3.834 | **+0.3803** | 3.4194 | +0.4147 | `1.550e-12` | `5.814e-47` |
| 38 | 298.45 | 3.861 | **+0.3894** | 3.4099 | +0.4508 | `1.550e-12` | `6.086e-47` |
| 39 | 306.31 | 3.887 | **+0.4117** | 3.3879 | +0.4988 | `1.644e-12` | `6.872e-47` |
| 40 | 314.16 | 3.912 | **+0.4660** | 3.3359 | +0.5761 | `1.733e-12` | `6.184e-47` |
| 41 | 322.01 | 3.937 | **+0.5587** | 3.2472 | +0.6895 | `1.843e-12` | `7.520e-47` |
| 42 | 329.87 | 3.961 | **+0.7928** | 3.2843 | +0.6765 | `1.869e-12` | `7.255e-47` |

Total runtime for all 27 certified bands (both $\beta_m$ and $\Lambda_m$): `1292.7 s` (`21.5 min`) on 4 workers.

---

## 3. Global Exhaustion Hinge: Vanishing Total Error Budget & Scaling

For the global operator via [Theorem 6 (Log 29 §5.2)](29_audited_log8_log9_mollified_positivity_and_scaling_obstructions.md#L231-L243), certifying strict positivity $\kappa(L_j) \sim 10^{-(5.3 e^{2L_j}-10)}$ is **not** needed: it suffices to prove along an exhaustion $L_j \to \infty$ that
$$Q|_{[-L_j, L_j]}(f, f) \ge -\eta_j\,\|f\|_2^2 \qquad \text{with } \eta_j \to 0.$$
Splitting the frequency line into:
1. the **outer high-frequency tail** $|t| \ge T_{\mathrm{quad}}(X) := 2\pi e^{\|P_L\|}$ (already unconditionally controlled by Theorem 3 with $M_{L,\delta}^{\mathrm{Schur}}$ or $\|P_L\|$),
2. the **intermediate band** $T_0(X) \le |t| \le T_{\mathrm{quad}}(X)$ (covered by tight-frame Gabor assembly with total error budget $E_{\mathrm{tot}}(X) = 2\sum_m \eta_m$), and
3. the **growing low-frequency block** $|t| \le T_0(X)$ (with lower bound $-\eta_{\mathrm{lo}}(X)\|f\|_2^2$),

yields $\eta(X) = \eta_{\mathrm{lo}}(X) + E_{\mathrm{tot}}(X)$.

### 3.1 Key Scaling Finding: Making $E_{\mathrm{tot}}(X) \to 0$ Across All $e^{\sqrt{X}}$ Bands Is NOT the Bottleneck
With fixed $\delta = O(1)$ (spacing $h_t = 2\pi/\delta$), the entire intermediate band $[T_0(X), T_{\mathrm{quad}}(X)]$ contains $M(X) \approx \frac{\delta}{2\pi} T_{\mathrm{quad}}(X) \sim \delta e^{\|P_L\|} \sim \delta e^{\sqrt{X}}$ bands. Because the Kaiser tight-frame stopband attenuation satisfies $\varepsilon_{\mathrm{stop}}^2 \asymp \beta^{3/2} e^{-2\beta}$, choosing the **uniform** Kaiser parameter
$$\beta(X) := \frac{1}{2}\|P_L\| + 2\log X + 4 \sim \frac{1}{2}\sqrt{X}$$
simultaneously satisfies:
1. **Total error budget vanishes polynomially across ALL $M(X) \sim e^{\sqrt{X}}$ bands:**
   $$E_{\mathrm{tot}}^{\mathrm{stop}}(X) \asymp M(X)\,A_L\,\beta(X)^{3/2} e^{-2\beta(X)} \asymp X^{1/2}\cdot X^{3/4} \cdot X^{-4} = O(X^{-11/4}) \to 0,$$
2. **Relative bandwidth vanishes at the bottom edge $T_0(X) = 8X$:**
   $$\frac{\Delta_{\mathrm{int}}(X)}{T_0(X)} = \frac{2\beta(X)/\delta}{8X} \asymp X^{-1/2} \to 0!$$

**Quantitative verification ([gabor_global_scaling.json](../data/gabor_global_scaling.json)):**

| $X = e^{2L}$ | $2L$ | $\|P_L\|$ | $\log T_{\mathrm{quad}}$ | $T_0 = 8X$ | Uniform $\beta(X)$ | $\Delta_{\mathrm{int}} / T_0$ | $E_{\mathrm{tot}}^{\mathrm{unif}}(X)$ | Dyadic $\beta(T_0)$ | $\Delta_{\mathrm{dyad}}(T_0) / T_0$ |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 16 | 2.773 | 3.633 | 5.47 | 128 | 11.36 | `2.22e-1` | `2.21e-6` | 10.11 | `1.97e-1` |
| 32 | 3.466 | 5.801 | 7.64 | 256 | 13.83 | `1.35e-1` | `2.79e-7` | 10.81 | `1.06e-1` |
| 64 | 4.159 | 8.670 | 10.51 | 512 | 16.65 | `8.13e-2` | `3.13e-8` | 11.46 | `5.59e-2` |
| 128 | 4.852 | 12.640 | 14.48 | 1024 | 20.02 | `4.89e-2` | `3.64e-9` | 12.11 | `2.96e-2` |
| 1024 | 6.931 | 33.60 | 35.44 | 8192 | 34.66 | `1.06e-2` | `5.91e-12` | 14.02 | `4.28e-3` |
| $10^6$ | 13.816 | 1050.0 | 1051.84 | $8\times 10^6$ | 556.63 | `1.74e-4` | **`1.25e-20`** | 19.54 | `6.11e-6` |

**$X = 32$ tight-frame numerical confirmation ([gabor_global_scaling.json](../data/gabor_global_scaling.json)):**
Using the exact same $\delta = 4/5, \beta = 24$ tight frame at $X = 32$ ($2L = 3.466$, $T_{\mathrm{quad}} = 2076.3$, Zhu $T_1 = 3.64 \times 10^8$), **all 22 consecutive bands** from $m = 31$ ($t = 243.47$) through $m = 52$ ($t = 408.41$) have strictly positive $\beta_m > 0$ ($\beta_{31} = +0.0030$, $\beta_{32} = +0.0757$, $\beta_{33} = +0.1143$, $\dots$, $\min_{32 \le m \le 52}\beta_m = +0.0146$), covering $[270, 380]$ at $7.7\times$ below $T_{\mathrm{quad}}$ and $1.3 \times 10^6\times$ below Zhu $T_1$ — matching the $T_0(X) \approx 8X$ threshold ($128$ at $X = 16$, $256$ at $X = 32$).

### 3.2 Precise Statement of the Remaining Global Hinge
Because $E_{\mathrm{tot}}(X) \to 0$ is already achievable across $[T_0(X), T_{\mathrm{quad}}(X)]$ with fixed $\delta$ and $\Delta_{\mathrm{int}} \ll T_0(X)$, the global exhaustion route to Theorem 6 now rests cleanly on **two explicit open analytic estimates**:

1. **Hinge A (Uniform analytic intermediate-band positivity):** Prove unconditionally for $X = e^{2L} \to \infty$ that for every band center $t_m \in [T_0(X), T_{\mathrm{quad}}(X)]$ (with $T_0(X) = X^{O(1)}$ and $\beta(X) = \frac12\|P_L\| + 2\log X + 4$), the compressed band operator satisfies
   $$C_{\chi_0}^*\big(\Omega^{(t_m)} - P_L^{(t_m)}\big) C_{\chi_0} \ge -\eta_m I \quad \text{on } L^2(-L, L) \qquad \text{with } 2\sum_m \eta_m \to 0.$$
   (This is strictly weaker than a pointwise bound $\sup P_L(t) < \Omega(t)$ — as Theorem 9 proves on $X = 16$ — because it only requires controlling the band-compressed quadratic form, not pointwise prime peaks.)
2. **Hinge B (Vanishing negative lower bound on the growing low-frequency block):** Prove unconditionally along an exhaustion $L_j \to \infty$ that the remaining low-frequency Weil block ($|t| \le T_0(X_j)$, plus pole and $(1 - \mathcal{W})$ transition) satisfies
   $$Q_{\mathrm{lo}}|_{[-L_j, L_j]}(f, f) \ge -\eta_j^{\mathrm{lo}}\,\|f\|_2^2 \qquad \text{with } \eta_j^{\mathrm{lo}} \to 0.$$
   (This is strictly weaker than certifying the exponentially tiny true minimum eigenvalue $\kappa(L_j) \sim 10^{-(5.3 X_j - 10)}$, yet together with Hinge A it implies $Q|_{[-L_j, L_j]} \ge -(\eta_j^{\mathrm{lo}} + E_{\mathrm{tot}}(X_j))\|\cdot\|_2^2 \to 0$, which by Theorem 6 yields global Weil positivity, RH, and the global self-adjoint dilation operator $H$ on $\mathcal{H}_Q \cong L^2(\sum m_\gamma \delta_\gamma)$.)

---

## 4. Updated Master Ledger (Through Log 31)

| Category | Item | Status / Quantitative Result | Source / Verification |
|---|---|---|---|
| **Continuum Theorem (Unconditional)** | **Theorem 9:** Audited intermediate-band assembly on $X = 16$, $[150, 300]$ | $0 \le \mathcal{W} \le 1$ (exact), $1 - 2.96\times 10^{-4} \le \mathcal{W}$ on $[150, 300]$, $\beta_{\mathrm{band}} = +0.0489$, $\widetilde{\Psi}_{\mathrm{band}}(t) \ge +0.04688$ $\forall t \in [150, 300]$, certified $E_{\mathrm{tot}} \le 9.207 \times 10^{-11}$ (54 signed bands, all $\Lambda_m < \Omega(t_m)$, zero float allowances) | [certified_gabor_band_X16.json](../data/certified_gabor_band_X16.json), [certify_gabor_band_X16.py](../scripts/certify_gabor_band_X16.py) |
| **Continuum Theorem (Unconditional)** | **Theorem 7:** Audited full-window Weil positivity at $\log 11 = 2.3979$ (past Zhu's withdrawn $2.38$) | $Q(f,f) \ge 6.2961989 \times 10^{-49}\|f\|_2^2$ (complex $f$; odd: $3.6938 \times 10^{-45}$) at $T^\sharp = 880, N = 810$ ($8.44\times$ below Zhu $T_1$) | [certified_mollified_log11.json](../data/certified_mollified_log11.json) |
| **Continuum Theorem (Unconditional)** | Full-window audited positivity at $1.6$, $\log 8$, $\log 9$ (Theorems 1, 4) & narrowed obstructions (Theorem 5, §5.1) | $1.017\times 10^{-17}$ ($1.6$), $3.548\times 10^{-33}$ ($\log 8$), $1.972\times 10^{-38}$ ($\log 9$); Theorem 5 narrowed to frequency-independent tail constants; §5.1 narrowed to local/pointwise-symbol factorizations | [Log 29](29_audited_log8_log9_mollified_positivity_and_scaling_obstructions.md), [Log 30](30_log11_certificate_and_intermediate_band_alignment.md) |
| **Continuum Theorem (Conditional)** | **Theorem 6:** Exhaustion-to-operator passage | $Q|_{[-L_j, L_j]} \ge -\eta_j\|\cdot\|_2^2$ ($\eta_j \to 0$) $\implies$ RH and global self-adjoint $H$ on $\mathcal{H}_Q \cong L^2(\sum m_\gamma \delta_\gamma)$ (distinct ordinates simple; $m_\gamma$ as spectral weights) | [Log 29 §5.2](29_audited_log8_log9_mollified_positivity_and_scaling_obstructions.md#L231-L243) |
| **Exact Finite-Algebra Result** | Exact spline-pencil simplicity on $[0, \log 8]$ (Theorem 2) | $\lambda_2/\lambda_1 > 16.4939$ ($q=15$) and $> 18.3045$ ($q=20$) on exact $(G, B)$ | [certified_spline_simplicity.json](../data/certified_spline_simplicity.json) |
| **Scaling Analysis / Numerical Observation** | Global $E_{\mathrm{tot}}(X)$ scaling & $X = 32$ tight-frame band | Uniform $\beta(X) = \frac12\|P_L\| + 2\log X + 4$ drives $E_{\mathrm{tot}}^{\mathrm{stop}}(X) = O(X^{-11/4}) \to 0$ ($1.25\times 10^{-20}$ at $X = 10^6$) with $\Delta_{\mathrm{int}}/T_0 \to 0$; on $X = 32$, all 22 bands in $[243.5, 408.4]$ have $\beta_m > 0$ ($8.5\times$ below $T_{\mathrm{quad}}$) | [gabor_global_scaling.json](../data/gabor_global_scaling.json), [analyze_gabor_global_scaling.py](../scripts/analyze_gabor_global_scaling.py) |
| **Open Global Hinge** | Hinges A & B (uniform analytic intermediate-band bound + vanishing negative low-frequency lower bound as $L_j \to \infty$) | **OPEN** (together imply Theorem 6's hypothesis and RH) | Section 3.2 |

---

## 5. Reproducibility Commands

```powershell
# 1. Audited continuum intermediate-band certificate on X = 16, [150, 300] (Theorem 9, zero float allowances)
python scripts/certify_gabor_band_X16.py --X 16 --delta_num 4 --delta_den 5 --beta 24 --Delta_int 61 --m1 16 --m2 42 --t_lo 150 --t_hi 300 --N 185 --n_pan_half 12 --dps 56 --bits 160 --workers 4 --out data/certified_gabor_band_X16.json

# 2. Global E_tot(X) scaling across [8X, T_quad(X)] and X = 32 tight-frame band probe
python scripts/analyze_gabor_global_scaling.py
```
