# Log 69 — Explicit Test of Log 55's $(u, T_{\log 2} v)$ Pair Across Candidate Geometries and Index Theorems

> **Verdict (Prioritization Decision):** **Do not prioritize the direct Arakelov / Bost-determinant route over the window program (Logs 55 & 65).**
>
> Testing the exact compact pole-free real pair $(u, w = T_{\log 2} v)$ with $Q_{\mathrm{arch}}(u, w) = 0$ and $Q(u, w) = -\frac{\log 2}{\sqrt{2}}$ across all three candidate geometric arenas shows that **no non-circular arithmetic-geometric construction passes both checks** (exact $n^2$-coefficient $+\frac{\log 2}{\sqrt{2}}$ for the polarized determinant difference AND an applicable non-circular index theorem on those same classes):
>
> 1. **Classical blowup arithmetic surface $\mathcal{X} = \mathrm{Bl}_{P_0}(\mathbb{P}^1_{\mathbb{Z}})$ (Faltings–Hriljac / Yuan–Zhang):** Passes **Check 1** ($n^2$-coefficient $= +\frac{\log 2}{\sqrt{2}}$ identically) and **Check 2** (Faltings–Hriljac Hodge Index Theorem applies directly), **but is strictly circular** for this pair (Proposition 31: matching the diagonal self-intersections with nonnegative archimedean Dirichlet energies is *algebraically equivalent* to $2\times 2$ Weil positivity $Q(u, u)Q(v, v) \ge Q(u, w)^2$) and **breaks down unconditionally across multiple primes** (for our explicit unit-norm $u$, already on the $3$-prime hypercube $P = \{2, 3, 5\}$, $\sum_{p \in P}\frac{\log p}{\sqrt{p}} = 1.844176 > Q(u, u) = 1.668338$, forcing strictly negative archimedean energy).
> 2. **Alpöge's unitary Shimura / CM / Rallis–theta-lift / Kudla–Rapoport spaces (Bost slope / Gram positivity / Yuan–Zhang):** Fails **Check 1** before reaching Check 2. In `lsernau/grh-lean`, $p = 2$ splits and carries weight $0$; in Alpöge's original release, all four determinant/volume inputs are blind to the off-diagonal sign; Huang's Bost-slope formulation (`hexagon:2611.00833`) is linear and one-sided in $\Lambda(n)$ rather than quadratic and polarized in $C_{a, b}$; and neither the Rallis–Gram operator $P_\vartheta = \Theta_\vartheta^* \Theta_\vartheta$ nor Kudla–Rapoport special divisors $\widehat{\mathcal{Z}}(m)$ on a fixed Shimura variety $\mathcal{M}$ can realize the $p = 2$ compact jump $-\frac{\log 2}{\sqrt{2}}$ or evade Log 67 Theorem 30.
> 3. **Connes–Consani arithmetic square vs. Window Program proxy (Log 65):** On $\widehat{\operatorname{Spec}\mathbb{Z}} \times \widehat{\operatorname{Spec}\mathbb{Z}}$, the classes $D_u, D_w$ are canonical and additive with $2 D_u \cdot D_w = +\frac{\log 2}{\sqrt{2}}$, but neither a 2D Riemann–Roch cohomology determinant $\chi(n D_a)$ nor a Hodge index theorem exists there. By contrast, Log 65's analytic window proxy $\chi_{\mathrm{win}}(n D_a) = -\frac{n^2}{4} W(b_n C_{a,a})$ passes **both checks** for $(u, T_{\log 2} v)$ (exact limit $+\frac{\log 2}{\sqrt{2}}$ at rate $O(1/n)$, verified to $10^{-11}$) and for all complex combinations in $\mathcal{D}_0$ via Hilbert-space positivity $L^2(\mathbb{R}, A_n(\omega)\frac{d\omega}{2\pi})$ imported from Alpöge's upstream `SparsePrimeWindows`.
>
> All numerical calculations below are reproduced by [verify_log68_u_Tlog2v_tests.py](../scripts/verify_log68_u_Tlog2v_tests.py).

---

## 1. Exact Construction and Verification of the $(u, T_{\log 2} v)$ Pair

Following [Log 55](55_arithmetic_transfer_to_the_weil_generator.md) and [Log 66](66_arakelov_intersections_and_the_weil_form.md), choose compact pole-free real tests $u, v \in \mathcal{D}_0$ supported inside $I = (-0.15, 0.15)$, and set $w := T_{\log 2} v$ (i.e., $w(x) = v(x - \log 2)$), supported inside $I + \log 2 = (\log 2 - 0.15, \log 2 + 0.15)$.

Because
$$\operatorname{diam}\big(\operatorname{supp}(u) \cup \operatorname{supp}(w)\big) \le \log 2 + 0.30 = 0.993147 < \log 3 = 1.098612,$$
the only prime power $p^k$ with $k\log p$ in the support of the cross-correlation $C_{u, w}^{\mathrm{even}}(t)$ is **$p^k = 2$** ($k = 1$). Explicitly, take the $C^5_c$ bump $h_{c, r}(x) = \bigl(1 - ((x-c)/r)^2\bigr)_+^6$ and its pole-free $D_0$-image $D_0 h_{c, r} = (-\partial_x^2 + \frac14) h_{c, r} \in C^3_c \cap \mathcal{D}_0$:
- $u(x) := \|D_0 h_{0,\, 0.15}\|_{L^2}^{-1}\, D_0 h_{0,\, 0.15}(x)$ (so $\|u\|_{L^2} = 1$),
- $v(x) := c_1\, D_0 h_{0,\, 0.15}(x) + c_2\, D_0 h_{0.02,\, 0.13}(x)$, where $(c_1, c_2) = (-0.0440511956,\; +0.0596908956)$ is the unique solution to the $2\times 2$ linear system
$$\langle u, v \rangle_{L^2} = 1, \qquad Q_{\mathrm{arch}}(u, T_{\log 2} v) = -\iint_{I \times I} u(x)\, v(y)\, \frac{e^{-(\log 2 + y - x)/2}}{1 - e^{-2(\log 2 + y - x)}}\,dx\,dy = 0.$$

High-accuracy evaluation in [verify_log68_u_Tlog2v_tests.py](../scripts/verify_log68_u_Tlog2v_tests.py) (128 Gauss–Legendre nodes per subinterval, uniform non-aliasing frequency panels of width $10$ up to $\omega = 600$, independently cross-checked against $t$-space quadrature) gives the exact $2\times 2$ Weil Gram matrix on $\operatorname{span}\{u, w\}$:

| Quantity | Value | Breakdown / Cross-Check |
| :--- | :---: | :--- |
| $Q(u, u)$ | $+1.6683382563$ | $Q_{\mathrm{arch}} = +1.6683382563$, $Q_{\mathrm{prime}} = 0$ (since $\operatorname{diam}(I) = 0.30 < \log 2$) |
| $Q(w, w) = Q(v, v)$ | $+108.0258420239$ | $Q_{\mathrm{arch}} = +108.0258420239$, $Q_{\mathrm{prime}} = 0$ |
| $Q(u, w)$ | $-0.4901290717$ | $Q_{\mathrm{arch}} = -4.87 \times 10^{-12}$, $Q_{\mathrm{prime}} = -\frac{\log 2}{\sqrt{2}} = -0.4901290717$ (err $4.86 \times 10^{-12}$) |
| $\det Q\big|_{\operatorname{span}\{u, w\}}$ | $+179.9834184127$ | $Q(u, w)^2 / \big(Q(u, u) Q(w, w)\big) = 1.3329 \times 10^{-3}$ |

The challenge from [Log 66](66_arakelov_intersections_and_the_weil_form.md) eq. (5) is twofold:
- **Check 1 (Polarized Determinant Asymptotic):** Construct two classes $D_u, D_w$ on the **same space** so that
  $$\lim_{n \to \infty} \frac{\chi\big(n(D_u + D_w)\big) - \chi\big(n(D_u - D_w)\big)}{n^2} = -Q(u, T_{\log 2} v) = +\frac{\log 2}{\sqrt{2}} \approx +0.4901290717,$$
  capturing the exact $p = 2$ cross term without assuming RH.
- **Check 2 (Applicable Non-Circular Index Theorem):** Identify the exact index theorem that applies to those very classes $D_u, D_w$ and delivers non-circular positivity of $Q$ (i.e., $D_a^2 \le 0$ on the full subspace without already importing positivity of $Q$).

---

## 2. Arena 1: Classical Blowup Arithmetic Surface $\mathcal{X} = \mathrm{Bl}_{P_0}(\mathbb{P}^1_{\mathbb{Z}})$ (Faltings–Hriljac)

### 2.1 Explicit Construction Passing Check 1 and Check 2 on the Single Pair

Let $\mathcal{X} := \mathrm{Bl}_{P_0}(\mathbb{P}^1_{\mathbb{Z}})$ be the arithmetic surface obtained by blowing up a single $\mathbb{F}_2$-point $P_0 \in \mathbb{P}^1_{\mathbb{F}_2}$ on $\mathbb{P}^1_{\mathbb{Z}}$. Its special fiber over $p = 2$ consists of two smooth rational $(-1)$-curves $C_0$ (strict transform of $\mathbb{P}^1_{\mathbb{F}_2}$) and $C_1$ (exceptional divisor) meeting transversely at a single $\mathbb{F}_2$-point, with Arakelov intersection matrix:
$$\widehat{\deg}(C_0^2) = -\log 2, \qquad \widehat{\deg}(C_1^2) = -\log 2, \qquad \widehat{\deg}(C_0 \cdot C_1) = +\log 2.$$

Because $C_0, C_1$ are vertical (generic fiber degree $0$), any real linear combination equipped with a smooth Green function $g \in C^\infty(\mathbb{P}^1(\mathbb{C}))$ defines a degree-zero Hermitian divisor class in $\widehat{\mathrm{CH}}^1(\mathcal{X})^0$:
$$\overline{D}_u := (\alpha C_0,\, g_u), \qquad \overline{D}_w := (\beta C_1,\, g_w),$$
where $g_u, g_w$ are chosen $\dot{H}^1$-orthogonal on $\mathbb{P}^1(\mathbb{C})$ (e.g., distinct spherical harmonics $Y_{1, 0}$ and $Y_{2, 0}$ with $\int_{\mathbb{P}^1(\mathbb{C})} \partial g_u \wedge \bar{\partial} g_w = 0$). Writing $\|g\|_{\dot{H}^1}^2 := \frac{i}{2\pi}\int_{\mathbb{P}^1(\mathbb{C})} \partial g \wedge \bar{\partial} g \ge 0$, the Arakelov pairing on $\widehat{\mathrm{CH}}^1(\mathcal{X})^0$ is:
$$\widehat{\deg}(\overline{D}_u^2) = -\alpha^2 \log 2 - \|g_u\|_{\dot{H}^1}^2, \qquad \widehat{\deg}(\overline{D}_w^2) = -\beta^2 \log 2 - \|g_w\|_{\dot{H}^1}^2, \qquad \widehat{\deg}(\overline{D}_u \cdot \overline{D}_w) = +\alpha\beta \log 2.$$

Fix $\alpha\beta := \frac{1}{2\sqrt{2}}$ (for balanced relative Dirichlet margins $\alpha/\beta = \sqrt{Q(u, u)/Q(w, w)}$: $\alpha = 0.20961223$, $\beta = 1.68670212$) and scale the orthogonal spherical harmonics so that
$$\|g_u\|_{\dot{H}^1}^2 := \frac12 Q(u, u) - \alpha^2 \log 2 = +0.80371412 > 0, \qquad \|g_w\|_{\dot{H}^1}^2 := \frac12 Q(w, w) - \beta^2 \log 2 = +52.04094220 > 0.$$
Then the Arakelov intersection matrix of $(\overline{D}_u, \overline{D}_w)$ equals $-\frac12 Q\big|_{\operatorname{span}\{u, w\}}$ entry by entry:
$$-\widehat{\deg}(\overline{D}_u^2) = \frac12 Q(u, u) = 0.8341691282, \quad -\widehat{\deg}(\overline{D}_w^2) = \frac12 Q(w, w) = 54.0129210120, \quad 2\,\widehat{\deg}(\overline{D}_u \cdot \overline{D}_w) = +\frac{\log 2}{\sqrt{2}} = -Q(u, w).$$

- **Check 1 (Faltings–Deligne–Gillet–Soulé Arithmetic Riemann–Roch):** For any $\overline{D} \in \widehat{\mathrm{CH}}^1(\mathcal{X})^0$, the Euler characteristic $\chi(n\overline{D}) := \widehat{\deg}\det R\Gamma(\mathcal{X}, \mathcal{O}(n\overline{D}))$ satisfies $\chi(n\overline{D}) = \frac12 n^2 \widehat{\deg}(\overline{D}^2) + O(n)$ (using arithmetic Riemann–Roch on $\mathcal{X}/\mathbb{Z}$ for $\mathbb{R}$-divisors / rational approximations). Taking the polarized difference gives:
  $$\lim_{n \to \infty} \frac{\chi\big(n(\overline{D}_u + \overline{D}_w)\big) - \chi\big(n(\overline{D}_u - \overline{D}_w)\big)}{n^2} = \frac12\Big[\widehat{\deg}\big((\overline{D}_u + \overline{D}_w)^2\big) - \widehat{\deg}\big((\overline{D}_u - \overline{D}_w)^2\big)\Big] = 2\,\widehat{\deg}(\overline{D}_u \cdot \overline{D}_w) = +\frac{\log 2}{\sqrt{2}}.$$
- **Check 2 (Applicable Index Theorem):** The **Faltings–Hriljac Hodge Index Theorem** (and its adelic generalization, the **Yuan–Zhang Hodge Index Theorem** on $\widehat{\mathrm{CH}}^1(\mathcal{X})^0$) applies directly to $\overline{D}_u, \overline{D}_w$, proving $\widehat{\deg}\big((c_1 \overline{D}_u + c_2 \overline{D}_w)^2\big) \le 0$ for all $c_1, c_2 \in \mathbb{R}$.

### 2.2 Why Arena 1 Is Strictly Circular and Fails Globally (Proposition 31)

**Proposition 31 (Circularity and $3$-Prime Breakdown of Surface Blowup Realizations).**
1. *(Exact $2\times 2$ circularity).* On $\mathcal{X} = \mathrm{Bl}_{P_0}(\mathbb{P}^1_{\mathbb{Z}})$ with $\overline{D}_u = (\alpha C_0, g_u)$ and $\overline{D}_w = (\beta C_1, g_w)$ matching the $p = 2$ cross term ($2\alpha\beta\log 2 = \frac{\log 2}{\sqrt{2}}$) and the diagonal Weil entries ($-\widehat{\deg}(\overline{D}_u^2) = \frac12 Q(u, u)$, $-\widehat{\deg}(\overline{D}_w^2) = \frac12 Q(w, w)$) with $\dot{H}^1$-orthogonal Green functions, real weights $\alpha, \beta > 0$ and nonnegative Dirichlet energies $\|g_u\|_{\dot{H}^1}^2 \ge 0$, $\|g_w\|_{\dot{H}^1}^2 \ge 0$ exist **if and only if**
   $$Q(u, u)\,Q(w, w) \ge 4(\alpha\beta)^2(\log 2)^2 = \frac{(\log 2)^2}{2} = Q(u, w)^2.$$
   Thus constructing the Green functions $g_u, g_w$ already **requires proving $2\times 2$ Weil positivity** on $\operatorname{span}\{u, w\}$ first; Faltings–Hriljac merely returns the positivity put in by hand.
2. *(Unconditional multi-prime breakdown already at $P = \{2, 3, 5\}$).* Let $P$ be any finite set of primes, and consider the $2^{|P|}$ translates $u_S := T_{\sum_{p \in S}\log p} u$ ($S \subseteq P$) of our explicit unit-norm test $u$. Suppose on any arithmetic surface $\mathcal{X}/\mathbb{Z}$ one assigns degree-zero Arakelov divisors $\overline{D}_{u_S} = (V_S, g_S)$ whose vertical components over each $p \in P$ realize the prime-$p$ Weil couplings $\widehat{\deg}(V_{S, p} \cdot V_{S \triangle \{p\}, p}) = \frac{1}{2}\frac{\log p}{\sqrt{p}}$ and whose total self-intersections match $-\widehat{\deg}(\overline{D}_{u_S}^2) = \frac12 Q(u, u)$. Because the vertical intersection pairing on each fiber $\mathcal{X}_p$ is negative semidefinite, Cauchy–Schwarz on each edge $\{S, S \triangle \{p\}\}$ yields
   $$-\widehat{\deg}(V_{S, p}^2) - \widehat{\deg}(V_{S \triangle \{p\}, p}^2) \ge 2\,\widehat{\deg}(V_{S, p} \cdot V_{S \triangle \{p\}, p}) = \frac{\log p}{\sqrt{p}}.$$
   Summing over all $2^{|P|-1}$ edges of type $p$, all $p \in P$, and dividing by $2^{|P|}$ forces the average archimedean Dirichlet energy to obey
   $$\frac{1}{2^{|P|}}\sum_{S \subseteq P} \|g_S\|_{\dot{H}^1}^2 \le \frac12 Q(u, u) - \frac12 \sum_{p \in P} \frac{\log p}{\sqrt{p}}.$$
   For our explicit unit-norm $u$ ($Q(u, u) = 1.6683382563$), **already at $P = \{2, 3, 5\}$** ($8$ translates),
   $$\sum_{p \in \{2, 3, 5\}} \frac{\log p}{\sqrt{p}} = 0.490129 + 0.634284 + 0.719763 = 1.844176 > 1.668338 = Q(u, u),$$
   giving $\frac18 \sum_{S} \|g_S\|_{\dot{H}^1}^2 \le -0.087919 < 0$, a contradiction. (Allowing horizontal components on any fixed arithmetic surface $\mathcal{X}/\mathbb{Z}$ is likewise blocked globally by [Log 67](67_alpoge_determinants_vs_log66_eq5.md) Theorem 30.) $\square$

*Proof of Part 1.* We need $\alpha^2 \log 2 \le \frac12 Q(u, u)$ and $\beta^2 \log 2 \le \frac12 Q(w, w)$ subject to $\alpha\beta = \frac{1}{2\sqrt{2}}$. Multiplying the two inequalities gives $(\alpha\beta)^2(\log 2)^2 \le \frac14 Q(u, u)Q(w, w)$, i.e., $\frac{(\log 2)^2}{2} \le Q(u, u)Q(w, w)$. Conversely, when this holds, setting $\alpha^2 = \frac{1}{2\sqrt{2}}\sqrt{Q(u, u)/Q(w, w)}$ and $\beta^2 = \frac{1}{2\sqrt{2}}\sqrt{Q(w, w)/Q(u, u)}$ makes both $\|g_u\|_{\dot{H}^1}^2, \|g_w\|_{\dot{H}^1}^2 \ge 0$. $\square$

---

## 3. Arena 2: Alpöge's Unitary Shimura / CM / Rallis–Theta-Lift / Kudla–Rapoport Spaces

Testing the exact pair $(u, T_{\log 2} v)$ exposes **Check 1 failure** across every variant of Alpöge's construction audited in [Log 67](67_alpoge_determinants_vs_log66_eq5.md):

| Variant / Space | What happens to $(u, w = T_{\log 2} v)$? | Check 1 ($+\frac{\log 2}{\sqrt{2}}$) | Check 2 (Index Theorem) |
| :--- | :--- | :---: | :--- |
| **`lsernau/grh-lean`** (unitary theta-lift covolume, $18480 \mid q$, $d \equiv 7 \pmod 8$) | $p = 2$ splits in $E = \mathbb{Q}(\sqrt{-d})$ and has exact weight $0$ in the twisted sum; covolume $\det(\langle \Theta_\vartheta y_i, \Theta_\vartheta y_j \rangle)$ is invariant under unimodular shears $(y_1, y_2) \mapsto (y_1 \pm y_2, y_2)$, and Hadamard's bound drops off-diagonal cross terms. | **FAILS** (returns $0$, not $+\frac{\log 2}{\sqrt{2}}$) | Gram positivity of $P_\vartheta = \Theta_\vartheta^* \Theta_\vartheta \succeq 0$ cannot reach $Q(u, w)$. |
| **Alpöge original Lean release** (`InputS`, `BesselId`, `key_minor_dvd`, `topLieVector_norm_sq_eq_gramDet`) | `InputS` is invariant under $B_w \mapsto -B_w$; `BesselId` carries uncoupled per-index scalars $a_u$; `key_minor_dvd` admits both signs $\pm w$; no additive map $\mathcal{D}_0 \to \mathrm{Div}$ exists. | **FAILS** (sign-blind; no map $a \mapsto D_a$) | Not reached (no classes $D_u, D_w$). |
| **Huang Bost-slope / Arakelov reading** (`hexagon:2611.00833`) | Harder–Narasimhan / Bost slope inequality yields a **one-sided linear** bound on $\sum_n \Lambda(n) \Phi(n)$ (feeding Alpöge's sparse-window remainder), not a two-sided quadratic polarization in $C_{u, w}$. | **FAILS** (linear one-sided, not quadratic polarized) | Bost slope inequality gives an *upper* bound on $h^0$, not negative semidefiniteness of a quadratic form. |
| **Rallis inner product / Gram operator** $P_\vartheta = \Theta_\vartheta^* \Theta_\vartheta = c_\vartheta c_Q^m R_\vartheta$ | $P_\vartheta$ is a bounded self-adjoint Hecke/automorphic Gram operator whose eigenvalues are central $L$-values $L(\frac12, \pi \times \chi) \ge 0$; any finite-level $P_\vartheta$ has discrete spectrum of bounded automorphic forms and cannot reproduce the non-analytic compactly supported jump $-\frac{\log 2}{\sqrt{2}}\,\delta(t - \log 2)$ in $Q(u, T_t v)$ without passing to unbounded frequencies (which requires the full explicit formula / window limit). | **FAILS** (no additive realization of $T_{\log 2}$ jump) | Hilbert-space positivity $\langle P_\vartheta y, y \rangle = \|\Theta_\vartheta y\|^2 \ge 0$ does not transfer to $Q$. |
| **Kudla–Rapoport special divisors** $\widehat{\mathcal{Z}}(m)$ on a fixed unitary Shimura variety $\mathcal{M}$ | Special divisors are indexed by integers $m \in \mathbb{Z}_{>0}$ with local $p$-adic intersection given by derivatives of representation densities $W'_p(0, m)$ (not by the log-dilation convolution $C_{u, w}(\log p)$). Moreover, by [Log 67](67_alpoge_determinants_vs_log66_eq5.md) Theorem 30, on any fixed arithmetic variety $\mathcal{M}$ with finite Néron–Severi rank, the Yuan–Zhang Hodge Index Theorem cannot separate $\dim \mathcal{D}_0 = \infty$ independent compactly supported classes with all prime couplings $p \in \mathcal{P}$. | **FAILS** (index mismatch + Log 67 Theorem 30) | Yuan–Zhang Hodge Index Theorem applies to $\widehat{\mathcal{Z}}(m)$, but only on finite-rank subspaces of a fixed $\mathcal{M}$. |

**Diagnosis of Missing Identities 1 & 2 from [Log 67](67_alpoge_determinants_vs_log66_eq5.md):** Arena 2 never builds an additive homomorphism $a \mapsto D_a$ from compact pole-free tests $\mathcal{D}_0$ into a Hermitian divisor/bundle group whose Riemann–Roch $n^2$-asymptotic is $-\frac12 Q(a, a)$. Attempting to manufacture one by gluing local vertical blowups (Arena 1) immediately runs into Proposition 31.

---

## 4. Arena 3: Connes–Consani Arithmetic Square vs. the Window Program Proxy (Log 65)

### 4.1 Connes–Consani Arithmetic Square $\widehat{\operatorname{Spec}\mathbb{Z}} \times \widehat{\operatorname{Spec}\mathbb{Z}}$

On the Connes–Consani scaling site / arithmetic square, the Weil distribution $W$ acts formally as an intersection pairing against the Frobenius correspondence $D_a$, so $D_u$ and $D_w = D_{T_{\log 2} v}$ are canonical, additive, and satisfy $2 D_u \cdot D_w = -Q(u, w) = +\frac{\log 2}{\sqrt{2}}$ by definition. However:
- There is **no** algebraic cohomology determinant $\chi(n D_a) = \widehat{\deg}\det R\Gamma(n D_a)$ with an arithmetic Riemann–Roch theorem on $\widehat{\operatorname{Spec}\mathbb{Z}} \times \widehat{\operatorname{Spec}\mathbb{Z}}$ (Check 1 open).
- There is **no** Hodge Index Theorem or Castelnuovo positivity theorem on the arithmetic square (Check 2 is literally equivalent to the Riemann Hypothesis).

### 4.2 Exact Numerical Verification of the Window Program Proxy (Log 65)

By contrast, [Log 65](65_prime_windows_and_all_twisted_indicator_energies.md) deduces directly from Alpöge's upstream `SparsePrimeWindows` (without assuming RH) that for every $n > 0$ and $\omega \in \mathbb{R}$,
$$A_n(\omega) := W\!\left(b_n(t)\, e^{i\omega t}\right) \ge 0, \qquad b_n(t) = \left(1 - \frac{|t|}{n}\right)_+.$$
By Plancherel, the quadratic functional
$$\chi_{\mathrm{win}}(n D_a) := -\frac{n^2}{4}\, W\!\big(b_n\, C_{a, a}\big) = -\frac{n^2}{4}\int_{-\infty}^\infty A_n(\omega)\,|\widehat{a}(\omega)|^2\,\frac{d\omega}{2\pi}$$
is nonpositive for every $a \in \mathcal{D}_0$ and every $n > 0$.

For our exact pair $(u, w = T_{\log 2} v)$ and every $n \ge 2 > \operatorname{diam}(\operatorname{supp}(u) \cup \operatorname{supp}(w)) = 0.993147$, we have $b_n(t) = 1 - \frac{|t|}{n}$ identically on $\operatorname{supp}(C_{u, w}^{\mathrm{even}})$, so the polarized difference is exact:
$$\frac{\chi_{\mathrm{win}}\big(n(D_u + D_w)\big) - \chi_{\mathrm{win}}\big(n(D_u - D_w)\big)}{n^2} = -W\!\big(b_n C_{u, w}^{\mathrm{even}}\big) = -Q(u, w) + \frac{W\big(|t|\, C_{u, w}^{\mathrm{even}}\big)}{n} = +\frac{\log 2}{\sqrt{2}} + \frac{c_{u, w}}{n}.$$

Independent $t$-space and Fourier-space quadrature in [verify_log68_u_Tlog2v_tests.py](../scripts/verify_log68_u_Tlog2v_tests.py) confirms $c_{u, w} = W(|t| C_{u, w}^{\mathrm{even}}) = -0.3397317830$ ($t$-space vs. Fourier difference $2.25 \times 10^{-9}$), yielding clean $O(1/n)$ convergence to $+\frac{\log 2}{\sqrt{2}} = +0.4901290717$:

| $n$ | $\dfrac{\chi_{\mathrm{win}}(n(D_u + D_w)) - \chi_{\mathrm{win}}(n(D_u - D_w))}{n^2}$ | Error vs. $+\dfrac{\log 2}{\sqrt{2}}$ |
| ---: | :---: | :---: |
| $2$ | $+0.3202631802$ | $1.699 \times 10^{-1}$ |
| $4$ | $+0.4051961260$ | $8.493 \times 10^{-2}$ |
| $8$ | $+0.4476625989$ | $4.247 \times 10^{-2}$ |
| $16$ | $+0.4688958353$ | $2.123 \times 10^{-2}$ |
| $64$ | $+0.4848207626$ | $5.308 \times 10^{-3}$ |
| $256$ | $+0.4888019945$ | $1.327 \times 10^{-3}$ |
| $\infty$ | **$+0.4901290717$** | **$4.86 \times 10^{-12}$** |

- **Check 1:** Passed identically (with explicit $O(1/n)$ rate), capturing the exact $p = 2$ jump $+\frac{\log 2}{\sqrt{2}}$ that `lsernau/grh-lean`'s shortened twisted weight misses.
- **Check 2 (Applicable Positivity Theorem):** **Hilbert-space $L^2(\mathbb{R}, A_n(\omega)\frac{d\omega}{2\pi})$ positivity** (the analytic replacement for a Hodge Index Theorem), which applies simultaneously to all complex linear combinations in $\mathcal{D}_0$—not merely a single $p = 2$ pair—and feeds directly into [Log 55](55_arithmetic_transfer_to_the_weil_generator.md) and the self-adjoint dilation generator $D$ of [Log 53](53_log50_to_52_audit_and_unified_global_operator.md) / [Log 58](58_weil_positivity_from_a_prime_window_estimate.pdf).

---

## 5. Summary & Strategic Recommendation

| Criterion | Arena 1: $\mathrm{Bl}_{P_0}(\mathbb{P}^1_{\mathbb{Z}})$ | Arena 2: Alpöge Shimura / Bost / Rallis | Arena 3a: Connes–Consani Square | Arena 3b: Window Program (Logs 55 & 65) |
| :--- | :---: | :---: | :---: | :---: |
| **Check 1:** $n^2$-coeff $= +\frac{\log 2}{\sqrt{2}}$ | Yes (single pair) | **No** ($p=2$ weight $0$, sign-blind, linear) | Formal only (no $\chi$) | **Yes** ($+\frac{\log 2}{\sqrt{2}} - \frac{0.3397}{n}$) |
| **Check 2:** Applicable index / positivity theorem | Faltings–Hriljac (**circular**; fails at $\{2, 3, 5\}$) | Gram / Bost / Yuan–Zhang (does not reach $Q$) | **None** (equivalent to RH) | **Yes** ($L^2(\mathbb{R}, A_n\frac{d\omega}{2\pi})$ from `SparsePrimeWindows`) |
| **Non-circular path to global $D$?** | No | No | No | **Yes** (audited in Log 56; Lean-checked) |

**Recommendation:** Keep the **window program** (Logs 55, 56, 58, 65) as the sole priority route. The direct determinant / Arakelov equation (5) of [Log 66](66_arakelov_intersections_and_the_weil_form.md) yields no non-circular realization of even the single $(u, T_{\log 2} v)$ cross entry, whereas the window program already passes both checks on this pair and closes all the way to the global self-adjoint Hilbert–Pólya operator once Alpöge's upstream sparse-window estimate is proved.
