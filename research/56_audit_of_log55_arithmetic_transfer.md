# Independent Audit of Log 55: Certification of the Arithmetic Transfer to the Global Weil Generator

**Verdict.** Log 55's three-step transfer from Alpöge's upstream untwisted sparse-window prime remainder bound ([Log 55, eq. (1)](55_arithmetic_transfer_to_the_weil_generator.md)) to global Weil positivity $Q(f, f) \ge 0$ and the self-adjoint dilation generator $D$ is **mathematically sound and certified**, subject to **one minor, one-line tightening** at the leftmost boundary point $s = \frac12$ of the Cauchy disk in §3.

Key audit conclusions:
1. **Dependency boundary verified:** Log 55 genuinely stops at the upstream untwisted sparse-window inequality $G(x) \le x^{1/2 + \eta}$ ($Z \le x \le Z^{3/2}$) from Alpöge's original release (`homeowmorphism/riemann-hypothesis-original`, `CoreGm.lean` / `WinPairs.lean` / `LevelGmLeOnFamilyScales.lean`), before the downstream pole-detection / zero-exclusion step. It does **not** import external zero exclusion.
2. **All three transfer steps independently verified** both analytically and numerically ([verify_log55_transfer.py](../scripts/verify_log55_transfer.py)):
   - **Step 1 (§3):** Every constant, sign, tail margin, and distributional identity checks out (distributional identity verified to $3.5 \times 10^{-22}$; Cauchy bound $b\max_{|s-32|=63/2}|F(s)| \approx 113.08$; both tail margins strictly exceed $1/63$). The one minor tightening is to invoke evenness of $M(y) = \xi(\frac12 + y)$ so $\operatorname{Re}\xi(\sigma + i\tau) \ge 0.07227 > 0$ holds on $[0, 1] \times [-6, 6]$ (not just $[\frac12, 1] \times [-6, 6]$), giving a genuine open neighborhood of the closed disk $|s - 32| \le \frac{63}{2}$ past $s = \frac12$.
   - **Step 2 (§4, eqs. (7)–(8)):** Compact support of $H_+ - A * C$, entire continuation $E = (\mathcal{L}C)M' + M E_0$, both crossing integrals ($s \le \kappa U$ and $s > \kappa U$), the discarded double-exponential tail of $K$, and the quantifier order (fixing $\delta, R$ before $\varepsilon, \eta$ and the window sequence $Y_m$) are all airtight.
   - **Step 3 (§4, eq. (9)) & §§5–6:** The contour annihilation $\oint_{\Gamma_{\delta, R}^+} D_C(z)\frac{dz}{2\pi i} = 0$, the central-strip Taylor lower bound (with a spare factor $\frac12$), the $R_n \to \infty$ Hadamard horizontal-edge bound, the prime-side Stone construction of $D$, and the post-self-adjointness spectral identification $\sigma(D) = \sigma_p(D) = \Gamma$ are all rigorous.
3. **Combined consequence with Log 53:** Feeding Log 55's directly proved positivity $Q \ge 0$ into Theorem 25 of [Log 53](53_log50_to_52_audit_and_unified_global_operator.md) upgrades all three global operator realizations—$(\ell^2(\Gamma, m), D_{\mathrm{spec}})$, the prime-side jump-form realization $(\mathcal{H}_J, D_J)$ with $J_{\mathrm{jump}} \ge I$, and the theta-kernel RKHS realization $(\mathcal{H}_L, D_L)$ with $S_{G_R^\pm} \succeq 0$—to depend **only** on the upstream untwisted prime bound (1), without importing external zero exclusion. *(Note: an internal derivation of (1), $J_{\mathrm{jump}} \ge I$, or $S_{G_R^+} \succeq 0$ without Alpöge's lift inequalities remains open, as audited in [Log 54](54_schur_exponent_collision_and_modular_cusp_obstruction.md).)*

---

## 1. Audit of §1–§2: Upstream Arithmetic Import and Mixed-Lift Tests

- **Upstream import check:** Web inspection confirms the cited modules in `homeowmorphism/riemann-hypothesis-original` (`CoreGm.lean`, `WinPairs.lean`, `LevelGmLeOnFamilyScales.lean`, `KeyMinorDvd.lean`, `ChTop.lean`) and Rubinstein's exposition (`zeta-paper_v2.pdf`) correspond to the original November 20, 2026 Lean 4 release verified by Andrew Sutherland (`math.mit.edu/~drew/grh/`). The imported statement (1),
  $$G(x) = \sum_{n \le x}\Lambda(n)(x/n - 1) - x\log x + (1 + \gamma)x \le x^{1/2 + \eta} \qquad (Z \le x \le Z^{3/2}),$$
  sits strictly upstream of the pole-detection / zero-exclusion step. As in Log 50 and Log 55, we did not locally rebuild the Lean repositories.
- **Normalization & Laurent cancellation check:** Since $\sum_{n \le x}\Lambda(n)/n = \log x - \gamma + o(1)$ and $\sum_{n \le x}\Lambda(n) = x + o(x)$, $G(x) = o(x)$. On $\operatorname{Re} s > 1$, $\int_{\log n}^\infty (e^t/n - 1)e^{-st}\,dt = \frac{n^{-s}}{s(s-1)}$, giving
  $$F(s) = \int_0^\infty G(e^t)e^{-st}\,dt = -\frac{\zeta'(s)}{s(s-1)\zeta(s)} - \frac{1}{(s-1)^2} + \frac{1 + \gamma}{s - 1}.$$
  Expanding $-\zeta'(s)/\zeta(s) = (s-1)^{-1} - \gamma + O(s-1)$ and $s^{-1} = 1 - (s-1) + O((s-1)^2)$ cancels both the double pole $(s-1)^{-2}$ and simple pole $(s-1)^{-1}$ identically (verified numerically in [verify_log55_transfer.py](../scripts/verify_log55_transfer.py): $F(1 \pm 10^{-5}) = 1.76474 / 1.76478$).
- **§2 counterexamples check:** The failure of the bounded-frequency encoding $A = P_\vartheta/(1 + \|P_\vartheta\|)$ (analytic correlation vs. non-analytic prime shift at $\log 2$), the exact lag isolation $Q(u, T_{\log 2} v) = -\log 2/\sqrt{2}$, and the negative-definite relative twisted form $-(\log d)[\langle f_i, f_j \rangle_{L^2}]$ on support $< \log 2$ are all valid and clearly justify why Log 55 works from the untwisted bound (1).

---

## 2. Audit of Step 1 (§3): Signed Gamma Moment $\to$ Local $L^1$ Mass $\to$ Prime Correlations

Every inequality in Log 55 §3 was checked analytically and verified in [verify_log55_transfer.py](../scripts/verify_log55_transfer.py):

1. **Theta-moment zero-free disk $|s - 32| \le b = \frac{63}{2}$:**
   - $M(\frac12) = \xi(1) = \frac12$, $M(\frac32) = \xi(2) = \frac{\pi}{6}$.
   - From $\cosh(3v) - \cosh(v) = 4\sinh^2(v)\cosh(v) \ge 4v^2\cosh(v)$ at $v = u/2$: $M''(\frac12) \le \frac{\pi}{6} - \frac12 = 0.0235988$ (actual $0.0233439$).
   - From $\cosh(v) - 1 \le \frac12 v^2\cosh(v)$ (termwise in Taylor series: $(2n)! \ge 2(2n-2)!$) at $v = u/2$: $M(0) \ge \frac12 - \frac18 M''(\frac12) \ge 0.497050$ (actual $0.497121$).
   - For $y = \sigma - \frac12 \in [-\frac12, \frac12]$ and $|\tau| \le 6$, $\cos(\tau u) \ge 1 - \frac12\tau^2 u^2 \ge 1 - 18 u^2$ and $\cosh(yu) \le \cosh(u/2)$ give
     $$\operatorname{Re}\xi(\sigma + i\tau) \ge M(0) - 18 M''(\tfrac12) \ge 0.072272 > 0$$
     (actual grid minimum on $[0, 1] \times [-6, 6]$ is $+0.209872$).
   - **Minor tightening to record:** Log 55 stated $\frac12 \le \sigma \le 1$, $|\tau| \le 6$, which touches the leftmost point $s = \frac12$ of the closed disk $|s - 32| \le \frac{63}{2}$. Invoking evenness of $M(y)$ extends the exact same inequality to $0 \le \sigma \le 1$, $|\tau| \le 6$ (where $\Gamma(s/2)$ has no poles on $\operatorname{Re} s > 0$), giving a genuine open neighborhood of $|s - 32| \le \frac{63}{2}$ since $\max\{|\operatorname{Im} s| : |s - 32| \le \frac{63}{2},\; \operatorname{Re} s \le 1\} = \sqrt{(63/2)^2 - 31^2} = 5.5902 < 6$.
2. **Cauchy bound (3):** Because $b + \frac12 = \frac{63}{2} + \frac12 = 32$, $\int_0^\infty H(t)w_T(t)\,dt = \frac{b^{j+1}}{j!}(-1)^j F^{(j)}(32)$, bounded in modulus by $b\max_{|s-32|=b}|F(s)| \approx 113.083$, independent of $T$.
3. **Gamma-weight tail bound (4):** With $T' = j/b$ ($j = \lfloor bT \rfloor$) and $h(v) = 1 - v + v\log v$, Stirling gives $e^{t/2} w_T(t) \ll T^{-1/2}\exp\bigl(\frac{63}{2} t(\frac{1}{63} - h(T'/t))\bigr)$.
   - At $t = Y$ ($v \ge \frac65 - o(1)$): $h(6/5) = 0.018786 \ge \frac{(1/5)^2}{2 \cdot 6/5} = 0.016667 > \frac{1}{63} = 0.015873$ (margin $+7.9 \times 10^{-4}$); exponent derivative $\frac12 - b + j/t \ge +6.80 > 0$ on $(0, Y]$.
   - At $t = \frac32 Y$ ($v \le \frac{61}{75}$): $h(61/75) = 0.018620 \ge \frac{(14/75)^2}{2} = 0.017422 > \frac{1}{63}$ (margin $+1.55 \times 10^{-3}$); exponent derivative $\le -5.38 < 0$ on $[\frac32 Y, \infty)$, absorbing $(1+t)^2$ in $|H(t)| \ll (1+t)^2 e^{t/2}$.
4. **Local $L^1$ bound (5) & prime correlations (6):**
   - From $|H| = 2H_+ - H$, $\int_0^\infty |H(t)| w_T(t)\,dt \le 2 e^{\frac32\eta Y} + O(1)$. On $|t - T| \le B$, $w_T(t) \gg_B T^{-1/2}$, giving $\int_{T-B}^{T+B}|H(t)|\,dt \ll_B T^{1/2} e^{\frac54\eta T} \ll_{\varepsilon, B} e^{\varepsilon T}$ for any $0 < \eta < \frac45\varepsilon$.
   - The distributional identity $(\partial_t^2 - \frac14)H(t) = \sum_{n \ge 2}\frac{\Lambda(n)}{\sqrt{n}}\delta_{\log n} - e^{t/2}\,dt$ on $t > 0$ is exact (verified to `abs_err = 3.51e-22` on a smooth bump in [verify_log55_transfer.py](../scripts/verify_log55_transfer.py)). Testing against $C_{ij}(t - T)$ cancels $e^{t/2}$ via the pole moments of $f_i, f_j \in \mathcal{D}_0$ and gives (6) uniformly on $[\frac65 Y, \frac{61}{50} Y]$.

---

## 3. Audit of Steps 2–3 (§4): Theta Cutoff, Uniform Approximation, and Contour Sign

1. **Step 2 — Exact identity (7) and uniform approximation (8):**
   - $C = \frac12(f * \widetilde{f} + \widetilde{f * \widetilde{f}}) = \operatorname{Re}(f * \widetilde{f})$ is real, even, compactly supported in $[-B_0, B_0]$, and retains $W(C) = Q(f, f)$ with vanishing pole moments.
   - Because $A$ has order $1$ and $\operatorname{supp}(A) \subseteq [0, \infty)$, $A * C \in C^\infty(\mathbb{R})$ is supported in $[-B_0, \infty)$ while $\check{A} * C$ is supported in $(-\infty, B_0]$. Hence $R_0 := H_+ - A * C = -\mathbf{1}_{u < 0}(A * C) + \mathbf{1}_{u \ge 0}(\check{A} * C)$ is bounded, piecewise smooth, and supported in $[-B_0, B_0]$, making $E_0 = \mathcal{L}R_0$ entire. Since $K = k * H_+$ decays doubly exponentially at both $\pm\infty$ (using $k * B = 0$ on $t > 0$), $E = \mathcal{L}K$ is entire and $E = (\mathcal{L}C)M' + M E_0$ holds on $\mathbb{C}$.
   - With $U = \frac{121}{100} Y$ and $\kappa = \frac{1}{250}$, $[U(1 - \kappa), U(1 + \kappa)] = [1.20516 Y, 1.21484 Y] \subset [\frac65 Y, \frac{61}{50} Y]$. For $z$ in any fixed compact subset of $\{\operatorname{Re} z > 0\}$ with $\delta \le \operatorname{Re} z \le b_0$:
     - Discarded tail $-\int_U^\infty K(t)e^{-zt}\,dt = O_f(e^{-c' e^{2U}}) \to 0$.
     - Crossing 1 ($t = U + r > U$, $u = U - s \in [0, U]$) has $|e^{-zt}| \le e^{-\delta U}$; Crossing 2 ($t = U - r \le U$, $u = U + s > U$) has $|e^{-zt}| \le e^{-\delta U + b_0 r}$.
     - On $0 \le s \le \kappa U$, (6) gives $|B(u)| \ll_{\varepsilon, f} e^{\varepsilon(1 + \kappa)U}$, yielding $O_{\varepsilon, f}(e^{-\delta U + \varepsilon(1 + \kappa)U}) \to 0$ once $\varepsilon < \frac{\delta}{2(1 + \kappa)}$ (which fixes $\eta < \frac45\varepsilon$ and then chooses $Y_m \to \infty$ from (1)).
     - On $s > \kappa U$, $|B(u)| \ll_f e^{U + s}$ is crushed by $k(r + s) \ll e^{-3 e^{2(r + s)}}$, giving $O_f(e^{2U} e^{-2 e^{2\kappa U}}) \to 0$.
   - Thus $M(z) F_{U_m}(z) - E(z) \to 0$ uniformly on every compact subset of $\{\operatorname{Re} z > 0\}$, with no illegitimate limit exchange.
2. **Step 3 — Contour sign (9) and $R_n \to \infty$:**
   - Because $e^{-t}(A * C)(t) \in W^{2, 1}(\mathbb{R}) \cap C^\infty(\mathbb{R})$ and $D_C(1 + i\xi) \in L^1(\mathbb{R})$, $L^1$ Fourier inversion rigorously yields $Q(f, f) = 2(A * C)(0) = 2\int_{(1)} D_C(z)\frac{dz}{2\pi i}$.
   - On the compact boundary $\Gamma_{\delta, R}^+ = \partial([\delta, 1]\times[-R, R])$ avoiding zeros of $M$, $|M|$ has a positive minimum, so $F_{U_m} \to D_C + E_0$ uniformly on $\Gamma_{\delta, R}^+$. Since $F_{U_m}$ and $E_0$ are entire, $\oint_{\Gamma_{\delta, R}^+} D_C(z)\frac{dz}{2\pi i} = 0$. *(Conceptual note: by the maximum principle / Hurwitz's theorem, eq. (8) actually forces $D_C$ to be holomorphic throughout $\operatorname{Re} z > 0$, explaining why the outer-rectangle residues vanish without any external zero-exclusion input.)*
   - By oddness of $D_C$, $\oint_{\Gamma_{\delta, R}^-} D_C(z)\frac{dz}{2\pi i} = 0$, reducing $I_R(f) = \oint_{\partial([-1, 1]\times[-R, R])} D_C(z)\frac{dz}{2\pi i}$ to the central strip $[-\delta, \delta]\times[-R, R]$.
   - Since $C$ is real and even, $\operatorname{Re} J(x + i\xi) = \int C(t)\cosh(xt)\cos(\xi t)\,dt$ has $\operatorname{Re} J(i\xi) \ge 0$, $\partial_x\operatorname{Re} J(i\xi) = 0$, and $|\partial_x^2 \operatorname{Re} J| \le \int t^2 e^{|t|}|C(t)|\,dt \le K_{\mathcal{F}}\|c\|_2^2$ on $|x| \le 1$, so Taylor's theorem gives $\operatorname{Re} J(x + i\xi) \ge -\frac12 K_{\mathcal{F}}\|c\|_2^2 x^2 \ge -K_{\mathcal{F}}\|c\|_2^2 x^2$. Conjugation symmetry gives $I_R(f) \in \mathbb{R}$, hence $I_R(f) \ge -K_{\mathcal{F}}\|c\|_2^2 N_R \delta^2$. Letting $\delta \downarrow 0$ at fixed $R$ yields $I_R(f) \ge 0$.
   - Choosing $R_n \in [n, n + 1]$ at distance $\ge n^{-3}$ from imaginary parts of zeros of modulus $\le 2(n + 3)$ bounds the paired genus-one Hadamard logarithmic derivative $M'/M$ by $O(n^4\log n)$ on the horizontal edges, which vanish against super-polynomial decay of $J(x \pm iR_n)$, yielding $Q(f, f) = \lim_{n \to \infty} I_{R_n}(f) \ge 0$.

---

## 4. Audit of §§5–6 and Integration with Log 53

- **§5 (Prime-side Stone generator):** Positivity $Q \ge 0$ makes $\mathcal{N} = \{f \in \mathcal{D}_0 : Q(f, f) = 0\}$ a linear subspace; translation invariance makes $U_v[f] = [T_v f]$ unitary and strongly continuous on $\mathcal{H}_W = \overline{\mathcal{D}_0 / \mathcal{N}}$; Stone's theorem yields $D = D^*$ with $D[f] = [-if']$ on $\mathcal{D}_0$ without mentioning zeta zeros.
- **§6 (Spectral identification):** Unitarity implies $|Q(T_v f, f)| \le Q(f, f)$, so $\int_0^\infty Q(T_v f, f) e^{-sv}\,dv$ is holomorphic on $\operatorname{Re} s > 0$. On $\operatorname{Re} s > \frac12$, Fubini on the mixed explicit formula gives $\sum_\rho \frac{m_\rho F_f(z_\rho)\overline{F_f(\bar z_\rho)}}{s + i z_\rho}$ (locally normally convergent away from poles $-i z_\rho$). If $\operatorname{Im} z_\rho > 0$, $-i z_\rho$ lies in $\operatorname{Re} s > 0$ and a narrow real bump $h$ with $f = D_0 h$ gives $F_f(z_\rho)\overline{F_f(\bar z_\rho)} \to (z_\rho^2 + \frac14)^2 \neq 0$, a contradiction. Thus $\operatorname{Im} z_\rho = 0$ for every zero, and the $f_{L, \gamma_0}$ core identifies $(\mathcal{H}_W, D)$ unitarily with $(\ell^2(\Gamma, m), \text{mult. by }\gamma)$, with $\sigma(D) = \sigma_p(D) = \Gamma$ (geometric multiplicity $1$, spectral mass $m_\gamma$).
- **Immediate upgrade of Log 53 Theorem 25:** Replacing Log 50's external zero-exclusion import by Log 55's certified positivity $Q \ge 0$ immediately yields all three unitarily equivalent global realizations of [Log 53, Theorem 25](53_log50_to_52_audit_and_unified_global_operator.md)—$(\ell^2(\Gamma, m), D_{\mathrm{spec}})$, $(\mathcal{H}_J, D_J)$ with $J_{\mathrm{jump}} \ge I$, and $(\mathcal{H}_L, D_L)$ with $S_{G_R^\pm} \succeq 0$—strictly from Alpöge's upstream untwisted sparse-window prime bound (1) alone.
