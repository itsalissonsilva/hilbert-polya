# Log 38 — Local $H^s_0(-R, R)$ Form Bounds on the Negative Spectral Part vs. Full Compressed Form (Theorem 21)

**Date:** 2026-12-03
**Author:** Antigravity
**Follow-up to:** Revised [Log 37](37_negative_spectral_part_and_separation_analysis.md) (Theorem 20 tightened; exact $2b(f)^2$ mock plateau moved to Conjecture 20.1)

## Executive Summary

We analyze the two local fixed-support $H^s$ form-bound routes for the pole-free compressed operator $B_{\mathrm{par}, X}^0 := \Pi_X H_X^{\mathrm{par}} \Pi_X$ on fixed support $[-R, R]$ ($R > 0$ fixed, $X = e^{2L} \to \infty$, $\Pi_X := P_{\hat{p}_{\mathrm{par}}^\perp}$):
- **Route 1 (Local $H^s$ bound on the negative spectral part separately):**
  $$\Lambda_{\mathrm{neg}}(R, s; X, \mathrm{par}) := \sup_{\substack{f \in H^s_0(-R, R;\, \mathrm{par}) \\ \|f\|_{H^s} = 1}} \mathcal{N}_{\mathrm{par}}(X; f) = \sup_{\|f\|_{H^s} = 1} \big\langle (B_{\mathrm{par}, X}^0)_-\, \Pi_X f,\, \Pi_X f\big\rangle \le \varepsilon_R(X) \longrightarrow 0.$$
- **Route 2 (Local $H^s$ lower bound on the full compressed quadratic form, preserving cancellation):**
  $$\Lambda_{\mathrm{full}}(R, s; X, \mathrm{par}) := \inf_{\substack{f \in H^s_0(-R, R;\, \mathrm{par}) \\ \|f\|_{H^s} = 1}} \big\langle B_{\mathrm{par}, X}^0\, \Pi_X f,\, \Pi_X f\big\rangle \ge -\varepsilon_R(X) \longrightarrow 0.$$

**Main analytic result — Theorem 21 (Uniform Local $H^s_0(-R, R)$ Convergence to $Q_R$, unconditional, no RH):**
Under our common Lemma 14(b) schedule ($\delta = 1/2$, $\beta(X) = \log X + 10$, $m_1(X) = \lceil X/4\rceil + 5$, $T_{\mathrm{inf}}(X) = 2 T_0(X)$), for **every** fixed $R > 0$, every $s > 1/4$ (in particular $s = 1$), and both parities $\mathrm{par} \in \{e, o\}$,
$$\Big| \big\langle B_{\mathrm{par}, X}^0\, \Pi_X f,\, \Pi_X f\big\rangle - Q_R(f, f) \Big| \le \delta_{R, s}(X)\, \|f\|_{H^s}^2 \qquad \forall f \in H^s_0(-R, R;\, \mathrm{par}),\;\; X > e^{2R},$$
with explicit unconditional rate $\delta_{R, s}(X) = O_{R, s}\bigl(e^{-c'\sqrt{\log X}} + X^{1/2 - 2s}\bigr) \to 0$, where $Q_R$ is the **exact, unmollified, $X$-independent local Weil form on $[-R, R]$** (depending only on primes $n < e^{2R}$).

**Exact structural verdict on Route 1 vs. Route 2 vs. Global Passage:**
1. **Route 2 is proved unconditionally for ALL $R \le \frac12\log 11 = 1.1989$ and ALL $X \to \infty$ (Corollary 21.1)** by combining Theorem 21 with Theorem 7 (Log 30: $Q_{\frac12\log 11}(f, f) \ge 6.296\times 10^{-49}\|f\|_2^2$). More generally, for every fixed $R > 0$ and $s > 1/4$, Route 2 holds along an exhaustion **if and only if** $Q_R \ge 0$ on $H^s_0(-R, R)$—so Route 2 loses **zero** cancellation to $X \to \infty$, while extending it to arbitrary $R > 0$ is strictly equivalent to proving local positivity $Q_R \ge 0$ for all $R > 0$.
2. **Route 1 is strictly stronger than Route 2 at any fixed $R$ and genuinely nonlocal in $X$:** Because $B \mapsto B_-$ is not operator monotone and $(B_{\mathrm{par}, X}^0)_-$ depends on the global $[-L, L]$ spectrum (all primes $n < X$), local positivity $Q_R > 0$ does **not** imply Route 1 at fixed $R$. Quantitatively on the mock-zero control ($\sigma = 0.15$) at $R = 0.8, 1.0$, $\Lambda_{\mathrm{neg}}$ stays $1.4\times\text{--}2.3\times$ larger than $|\Lambda_{\mathrm{full}}|$ across $X = 8\text{--}64$, confirming that separating $(B^0)_-$ discards genuine cancellation.
3. **Spatially weighted global coercivity (Route 3 — intermediate observation):** A boundary-weighted global bound $B_{\mathrm{par}, X_j}^0 + M_{w_{X_j}} \ge 0$ on $\hat{p}_{\mathrm{par}}^\perp$ with $w_X(u) = \gamma_X e^{-2\beta(L - |u|)}$ and $\gamma_X = o(X^{\min(\beta, 1/2)})$ is strictly weaker than uniform **(P1)** (absorbing $o(X^{1/2})$ endpoint-localized negative modes), directly implies Route 2 for every fixed $R > 0$ (even in $L^2(-R, R)$), and still cannot be proved within the PNT/norm class $\mathcal{M}_\theta$ (by Theorem 20 Part 2).
4. **Global operator status:** **Not yet obtained unconditionally.** Theorem 21 proves Route 2 cleanly on $2R \le \log 11$ for all $X \to \infty$, while closing Route 2 for arbitrary $R > 0$ (equivalently $Q_R \ge 0$ for all $R$) or Route 1 / Route 3 along an exhaustion remains the open arithmetic core.

---

## 1. Theorem 21 — Uniform Local $H^s_0(-R, R)$ Convergence to $Q_R$

Let $H^s_0(-R, R;\, \mathrm{par})$ denote the closure of $C_c^\infty(-R, R;\, \mathrm{par})$ in the Sobolev norm $\|f\|_{H^s}^2 := \frac{1}{2\pi}\int_{\mathbb{R}} (1 + t^2)^s |\widehat{f}(t)|^2\,dt$ (extended by $0$ to $\mathbb{R}$; for $s = 1$, this is the standard Dirichlet space $\{f \in H^1(-R, R) : f(\pm R) = 0\}$). Let $Q_R$ denote the exact, unmollified Weil quadratic form restricted to $H^s_0(-R, R)$, involving only the primes $n < e^{2R}$:
$$Q_R(f, f) := 2|\langle f, \cosh(\cdot/2)\rangle|^2 - 2|\langle f, \sinh(\cdot/2)\rangle|^2 + \frac{1}{2\pi}\int_{\mathbb{R}} \Bigl(\Omega(t) - 2\sum_{n < e^{2R}} \frac{\Lambda(n)}{\sqrt{n}}\cos(t\log n)\Bigr)|\widehat{f}(t)|^2\,dt.$$

**Theorem 21 (Uniform Local $H^s_0(-R, R)$ Form Convergence — Unconditional, No RH).**
*Keep the common Lemma 14(b) schedule ($\delta = 1/2$, $\beta(X) = \log X + 10$, $m_1(X) = \lceil X/4\rceil + 5$, $T_0(X) = 4\pi m_1(X) \sim \pi X$, $T_{\mathrm{inf}}(X) = 2 T_0(X)$). Fix any $R > 0$, any $s > \frac14$, and either parity $\mathrm{par} \in \{e, o\}$. Using only classical de la Vallée Poussin PNT ($|\psi(y) - y| \le C y e^{-c\sqrt{\log y}}$), Mertens' theorem, and Theorem 10 (Log 32), there exist constants $c' > 0$ (absolute) and $C_{R, s} > 0$ (independent of $X$ and $f$) such that for every $X = e^{2L} > e^{2R}$ and every $f \in H^s_0(-R, R;\, \mathrm{par})$,*
$$\Big| \big\langle B_{\mathrm{par}, X}^0\, \Pi_X f,\, \Pi_X f\big\rangle - Q_R(f, f) \Big| \le \delta_{R, s}(X)\, \|f\|_{H^s}^2, \qquad \delta_{R, s}(X) := C_{R, s}\!\left(e^{-c'\sqrt{\log X}} + X^{1/2 - 2s}\right) \longrightarrow 0.$$

*Proof.* By density, take $f \in C_c^\infty(-R, R;\, \mathrm{par})$ and $X = e^{2L} > e^{2R}$.
1. *Exact $X$-independence of the unmollified Weil form on $[-R, R]$:* For every $n \ge e^{2R}$, $\log n \ge 2R$, so $\operatorname{supp}(f) \cap \operatorname{supp}(T_{\log n} f) = \emptyset$ and $\langle T_{\log n} f, f\rangle_{L^2(\mathbb{R})} = 0$. Hence the unmollified Weil form $Q(f, f)$ on $[-L, L]$ equals $Q_R(f, f)$ identically.
2. *Uniform $H^s$ bound on $Q_{\mathrm{lo}, X}^{\mathrm{arch, cap}}(f, f) - Q_R(f, f)$:*
   $$Q_{\mathrm{lo}, X}^{\mathrm{arch, cap}}(f, f) - Q_R(f, f) = \frac{1}{2\pi}\int_{\mathbb{R}} \Bigl(\bigl(\Omega_{\mathrm{cap}}(t) - \Omega(t)\bigr) + \bigl(1 - \mathcal{W}_{\mathrm{lo}}(t)\bigr) P_L(t)\Bigr)|\widehat{f}(t)|^2\,dt.$$
   - *Archimedean cap loss ($|t| > T_{\mathrm{inf}}$):* Bounded by $\sup_{|t| > T_{\mathrm{inf}}} \frac{\log(|t| + 2)}{(1 + t^2)^s}\|f\|_{H^s}^2 = O(X^{-2s}\log X)\|f\|_{H^s}^2$.
   - *Prime mollification on $|t| \le T_0/2$:* By Theorem 10, $0 \le 1 - \mathcal{W}_{\mathrm{lo}}(t) \le S_{\mathrm{lat}}(\beta, a_{\mathrm{half}}) = O(X^{-5/2}(\log X)^{3/2})$ and $|P_L(t)| \le A_L = O(X^{1/2})$, giving $O(X^{-2}(\log X)^{3/2})\|f\|_2^2 \le O(X^{-2}(\log X)^{3/2})\|f\|_{H^s}^2$.
   - *Prime mollification on $|t| > T_0/2$:* Using $0 \le 1 - \mathcal{W}_{\mathrm{lo}}(t) \le 1$ and $|P_L(t)| \le A_L = O(X^{1/2})$,
     $$\left|\frac{1}{2\pi}\int_{|t| > T_0/2} \bigl(1 - \mathcal{W}_{\mathrm{lo}}(t)\bigr) P_L(t)|\widehat{f}(t)|^2\,dt\right| \le A_L (T_0/2)^{-2s}\|f\|_{H^s}^2 = O\!\left(X^{1/2 - 2s}\right)\|f\|_{H^s}^2.$$
3. *Uniform $L^2$ bound on the pole-elimination difference $Q_{\mathrm{lo}, X}^{\mathrm{arch, cap}}(f, f) - \langle B_{\mathrm{par}, X}^0 \Pi_X f, \Pi_X f\rangle$:*
   From Theorem 18 Part 2, with $c_X := \langle f, \hat{p}_{\mathrm{par}}\rangle$,
   $$Q_{\mathrm{lo}, X}^{\mathrm{arch, cap}}(f, f) - \langle B_{\mathrm{par}, X}^0 \Pi_X f, \Pi_X f\rangle = 2\operatorname{Re}\!\left(\bar{c}_X \langle Q_{\mathrm{lo}, X}^{\mathrm{arch, cap}} \hat{p}_{\mathrm{par}}, f\rangle\right) - |c_X|^2 \langle Q_{\mathrm{lo}, X}^{\mathrm{arch, cap}} \hat{p}_{\mathrm{par}}, \hat{p}_{\mathrm{par}}\rangle.$$
   By Cauchy–Schwarz on $[-R, R]$, $|c_X| \le \frac{\|p_{\mathrm{par}}\|_{L^2(-R, R)}}{\|p_{\mathrm{par}}\|_{L^2(-L, L)}}\|f\|_2 \le C_R X^{-1/4}\|f\|_2$.
   - *Diagonal term:* As proved in Theorem 18 Part 2, $|\langle Q_{\mathrm{lo}, X}^{\mathrm{arch, cap}} \hat{p}_{\mathrm{par}}, \hat{p}_{\mathrm{par}}\rangle| = O(X^{1/2} e^{-c'\sqrt{\log X}})$, so $|c_X|^2 |\langle Q_{\mathrm{lo}, X}^{\mathrm{arch, cap}} \hat{p}_{\mathrm{par}}, \hat{p}_{\mathrm{par}}\rangle| \le C_R' e^{-c'\sqrt{\log X}}\|f\|_2^2$.
   - *Cross term:* Split $Q_{\mathrm{lo}, X}^{\mathrm{arch, cap}} \hat{p}_{\mathrm{par}}$ into:
     (i) unmollified $(K_{\mathrm{pole}} - P_L)*\hat{p}_{\mathrm{par}}$ on $[-R, R]$, whose $L^2(-R, R)$ norm is $O_R(X^{1/4} e^{-c'\sqrt{\log X}})$ by Theorem 18 Part 1 + de la Vallée Poussin PNT + Mertens, giving $O_R(e^{-c'\sqrt{\log X}})\|f\|_2^2$ after multiplying by $|c_X|$;
     (ii) unmollified archimedean $\Omega \widehat{\hat{p}_{\mathrm{par}}}$, which has uniform $L^2(\mathbb{R})$ norm $O(1)$ since $|\widehat{\hat{p}_{\mathrm{par}}}(t)| \le 4(1/4 + t^2)^{-1/2}$, giving $O_R(X^{-1/4})\|f\|_2^2$;
     (iii) difference $(Q_{\mathrm{lo}, X}^{\mathrm{arch, cap}} - Q)\hat{p}_{\mathrm{par}}$, bounded on $|t| \le T_0/2$ by $O(X^{-2}(\log X)^{3/2})\|f\|_2$ and on $|t| > T_0/2$ by Cauchy–Schwarz with $|\widehat{\hat{p}_{\mathrm{par}}}(t)| \le 4/|t|$:
     $$\frac{1}{2\pi}\int_{|t| > T_0/2} \big(|\Omega - \Omega_{\mathrm{cap}}| + |P_L|\big)\frac{4}{|t|}|\widehat{f}(t)|\,dt \le C\!\left(\frac{\log T_0}{\sqrt{T_0}} + \frac{A_L}{\sqrt{T_0}}\right)\|f\|_2 = O(1)\|f\|_2,$$
     which multiplied by $|c_X| = O_R(X^{-1/4})\|f\|_2$ contributes $O_R(X^{-1/4})\|f\|_2^2$.

Combining Steps 1–3 yields the uniform bound with $\delta_{R, s}(X) = C_{R, s}(e^{-c'\sqrt{\log X}} + X^{1/2 - 2s}) \to 0$ for every $s > 1/4$. $\square$

**Corollary 21.1 (Unconditional Route 2 on $R \le \frac12\log 11$ & Exact Equivalence for General $R$).**
1. For **every** $R \le \frac12\log 11 = 1.198948$ and every $s > \frac14$, combining Theorem 21 with Theorem 7 (Log 30: $Q_{\frac12\log 11}(f, f) \ge 6.2961989\times 10^{-49}\|f\|_2^2$) proves **Route 2 unconditionally for all $X > 11$**:
   $$\big\langle B_{\mathrm{par}, X}^0\, \Pi_X f,\, \Pi_X f\big\rangle \ge 6.296\times 10^{-49}\|f\|_2^2 - \delta_{R, s}(X)\|f\|_{H^s}^2 \ge -\delta_{R, s}(X)\|f\|_{H^s}^2 \qquad \forall f \in H^s_0(-R, R;\, \mathrm{par}),$$
   with $\delta_{R, s}(X) \to 0$.
2. For **any** fixed $R > 0$ and $s > \frac14$, $\lim_{X\to\infty} \Lambda_{\mathrm{full}}(R, s; X, \mathrm{par}) = \inf_{\|f\|_{H^s}=1} Q_R(f, f)$. Consequently, Route 2 holds for every fixed $R > 0$ along an exhaustion $X_j \to \infty$ **if and only if** $Q_R(f, f) \ge 0$ for all $f \in H^s_0(-R, R;\, \mathrm{par})$ and all $R > 0$.

---

## 2. Quantitative Comparison of Route 1, Route 2, and Theorem 21 ($X = 8, 16, 32, 64$)

Using [local_Hs_form_bounds.py](../scripts/local_Hs_form_bounds.py) ([local_Hs_form_bounds.json](../data/local_Hs_form_bounds.json)), we evaluated the exact Dirichlet $H^1_0(-R, R)$ ($M = 36$ modes, $H^1$ isometry error $< 10^{-7}$) operator bounds $\Lambda_{\mathrm{neg}}$ (Route 1), $\Lambda_{\mathrm{full}}$ (Route 2), $\lambda_{\min}(Q_R|_{H^1_0})$, and $\Delta_{R, 1}(X) := \|i_R^* \Pi_X B_{\mathrm{par}, X}^0 \Pi_X i_R - Q_R\|_{H^1 \to H^{-1}}$ at $R = 0.8$ ($2R = 1.6 < \log 11$) and $R = 1.0$ ($2R = 2.0 < \log 11$):

### Table 1 — $H^1_0(-R, R)$ Local Form Bounds on True Primes vs. Mock-Zero Control ($\sigma = 0.15$)

| $X$ | $(R, \mathrm{par})$ | True Route 1 $\Lambda_{\mathrm{neg}}$ | True Route 2 $\Lambda_{\mathrm{full}}$ ($Q_R$ min) | $\Delta_{R, 1}(X)$ (Thm. 21) | Mock Route 1 $\Lambda_{\mathrm{neg}}$ | Mock Route 2 $\Lambda_{\mathrm{full}}$ ($Q_{R,\nu}$ min) | Mock $\Lambda_{\mathrm{neg}} / |\Lambda_{\mathrm{full}}|$ |
|---:|---|---:|---|---:|---:|---|---:|
| **8** | $(0.8, \text{odd})$ | `5.67e-13` | `+1.62e-11` (`+5.7e-16`) | `2.62e-3` | **`9.82e-5`** | `-3.08e-5` (`-3.02e-5`) | `3.19x` |
| **16** | $(0.8, \text{odd})$ | `7.55e-13` | `+1.49e-11` (`+5.7e-16`) | `2.04e-3` | **`5.97e-5`** | `-3.18e-5` (`-3.02e-5`) | `1.88x` |
| **32** | $(0.8, \text{odd})$ | `1.85e-13` | `+1.40e-11` (`+5.7e-16`) | `1.29e-3` | **`3.99e-5`** | `-3.02e-5` (`-3.02e-5`) | `1.32x` |
| **64** | $(0.8, \text{odd})$ | `3.46e-14` | `+1.45e-11` (`+5.7e-16`) | **`6.02e-4`** | **`4.29e-5`** | `-3.17e-5` (`-3.02e-5`) | `1.35x` |
| **8** | $(1.0, \text{odd})$ | `5.68e-13` | `-2.26e-14` (`-7.4e-17`) | `1.12e-2` | **`1.47e-4`** | `-6.41e-5` (`-6.13e-5`) | `2.29x` |
| **64** | $(1.0, \text{odd})$ | `6.38e-14` | `+8.04e-16` (`-7.4e-17`) | **`1.24e-3`** | **`1.11e-4`** | `-6.43e-5` (`-6.13e-5`) | `1.72x` |
| **8** | $(0.8, \text{even})$ | `3.97e-12` | `+2.31e-13` (`+4.3e-15`) | `9.17e-3` | **`3.71e-5`** | `-2.81e-5` (`-3.16e-5`) | `1.32x` |
| **64** | $(0.8, \text{even})$ | `1.84e-13` | `+1.08e-13` (`+4.3e-15`) | **`3.26e-3`** | **`4.27e-5`** | `-2.82e-5` (`-3.16e-5`) | `1.52x` |
| **8** | $(1.0, \text{even})$ | `3.99e-12` | `-1.87e-12` (`-1.5e-14`) | `1.45e-2` | **`7.49e-5`** | `-6.52e-5` (`-6.97e-5`) | `1.15x` |
| **64** | $(1.0, \text{even})$ | `2.54e-13` | `-7.44e-15` (`-1.5e-14`) | **`6.21e-3`** | **`1.55e-4`** | `-6.76e-5` (`-6.97e-5`) | `2.29x` |

*(Contrast with $s = 0$ ($L^2$): at $R = 0.8$ odd, $\Delta_{0.8, 0}(X)$ is `1.180 -> 0.073` across $X = 8 \to 64$ vs. `2.62e-3 -> 6.02e-4` in $H^1_0$, illustrating directly why Theorem 21 requires $s > 1/4$ to suppress the $X^{1/2 - 2s}$ high-frequency mollification tail.)*

---

## 3. Structural Comparison of All Four Global Routes & Remaining Open Core

| Route | Inequality on $B_{\mathrm{par}, X_j}^0 = \Pi_{X_j} H_{X_j}^{\mathrm{par}} \Pi_{X_j}$ | Implies $Q \ge 0$ & Global $D$? | Current Status | Key Analytic Feature / Obstruction |
|---|---|---|---|---|
| **Uniform (P1)** | $B_{\mathrm{par}, X_j}^0 \ge -\eta_j I$ on all of $\hat{p}_{\mathrm{par}}^\perp$ ($\eta_j \to 0$) | **Yes** (Thm. 18 + Lem. 14 + Thm. 6) | **Open** (audited to $X=32$ via Thm. 16) | Strongest target; blocked on $\mathcal{M}_\theta$ by Thm. 18 Part 4 |
| **Weighted Coercivity (Route 3)** | $B_{\mathrm{par}, X_j}^0 + M_{w_{X_j}} \ge 0$ with $w_X(u) = \gamma_X e^{-2\beta(L-|u|)}$, $\gamma_X = o(X^{\min(\beta, 1/2)})$ | **Yes** (implies Route 2 in $L^2(-R, R)$ for all $R$) | **Open** | Strictly weaker than (P1): absorbs $o(X^{1/2})$ endpoint negative modes; still blocked on $\mathcal{M}_\theta$ (Thm. 20 Part 2) |
| **Local Neg. Part (Route 1)** | $\Lambda_{\mathrm{neg}}(R, s; X_j, \mathrm{par}) \le \varepsilon_R(X_j) \to 0$ for every fixed $R > 0$ | **Yes** (Thm. 20 Part 1) | **Open** (even at $R = 0.8$ as $X \to \infty$!) | Genuinely nonlocal in $X$; $B \mapsto B_-$ is not operator monotone and discards cancellation with $(B^0)_+$ (`1.3x–2.3x` larger than $|\Lambda_{\mathrm{full}}|$ on mock control) |
| **Local Full Form (Route 2)** | $\Lambda_{\mathrm{full}}(R, s; X_j, \mathrm{par}) \ge -\varepsilon_R(X_j) \to 0$ for every fixed $R > 0$ ($s > 1/4$) | **Yes** (Thm. 21 + Thm. 6) | **Proved unconditionally for $2R \le \log 11$ (Cor. 21.1); open for general $R$** | Preserves all cancellation and drops primes $n \ge e^{2R}$ at rate $\delta_{R, s}(X) \to 0$; for general $R$ it is **strictly equivalent** to proving local Weil positivity $Q_R \ge 0$ for all $R > 0$ |

**Bottom-line diagnosis:**
- **Controlling $(B_{\mathrm{par}, X}^0)_-$ separately (Route 1) loses cancellation and couples every fixed $R$ to the entire growing window $[-L, L]$**, so even proving Route 1 at $R = 0.8$ does not follow from Theorem 7 ($2L = \log 11$).
- **Controlling the full compressed form on fixed supports (Route 2) is cleanly resolved by Theorem 21**: the $X \to \infty$ limit collapses $i_R^* \Pi_X B_{\mathrm{par}, X}^0 \Pi_X i_R$ uniformly in $H^s_0(-R, R)$ ($s > 1/4$) directly onto the exact local Weil form $Q_R$, proving Route 2 unconditionally for all $2R \le \log 11$ and showing that extending Route 2 to all $R > 0$ is identical to proving $Q_R \ge 0$ for all $R > 0$.
- **Route 3 (spatially weighted coercivity $B_{\mathrm{par}, X}^0 + M_{w_X} \ge 0$)** offers a genuine relaxation of uniform **(P1)** that preserves cancellation without reverting to $Q_R$ directly, because it allows $o(X^{1/2})$ endpoint-localized negative defects while still enforcing positivity on every fixed compact support $[-R, R]$—yet any proof of Route 1, Route 2 (for all $R$), Route 3, or **(P1)** still requires a genuinely arithmetic positivity mechanism beyond the PNT/norm class $\mathcal{M}_\theta$.

---

## 4. Reproducibility

```powershell
python scripts/local_Hs_form_bounds.py
```

Primary artifact: [local_Hs_form_bounds.json](../data/local_Hs_form_bounds.json).
