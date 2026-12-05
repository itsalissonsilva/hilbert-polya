# Log 71 — Can a Determinant Construction Turn $P^2 > 0$ into a Nonzero Effective Correspondence Without Importing Weil Positivity?

> **Verdict:** **No — neither Alpöge's determinant construction nor any purely signed determinant-of-cohomology asymptotic $\chi(nP) = \frac12 n^2 \langle P, P \rangle_{\mathrm{CC}} + o(n^2)$ can force Step 1 ($P^2 > 0 \implies \pm nP \sim_{\deg} E > 0$) on the arithmetic square without already importing an independent higher-cohomology sign theorem (which itself requires coupling both the multiplicity-$1$ Euler product and global theta modularity).**
>
> Three exact findings pin this down:
> 1. **Exact degree-preserving equivalence & Step 2 on $\mathcal{N}$ (§1):** On the augmented Néron–Severi space $\mathcal{N}$ of [Log 70](70_cohomological_intersection_theory_on_the_arithmetic_square.md), the numerical radical is the theta-principal ideal $\ker(\mathcal{I}) = \{D^{\mathrm{prim}}(h) : W * h = 0\}$. Riemann's strictly positive theta kernel $\Phi > 0$ yields the exact arithmetic linear equivalence **$4 D_\Phi \equiv H + V \pmod{\ker\mathcal{I}}$** ($M_+(\Phi) = M_-(\Phi) = \frac14$, $(4 D_\Phi)^2 = +2 = (H + V)^2$). **Step 2** holds unconditionally on the correspondence cone $\mathcal{C}^+ = \{(f, \alpha, \beta) : f \ge 0, \alpha \ge 0, \beta \ge 0\}$: every nonzero $E \in \mathcal{C}^+$ satisfies $E \cdot (H + V) > 0$.
> 2. **Exact obstruction to determinant-driven Step 1 (Theorem 34, §§2–3):**
>    - **Alpöge's released determinant / Bost-slope construction** produces nonzero automorphic cusp forms $F \in H^0(X_K, \mathcal{E})$ on a fixed unitary Shimura variety $X_K$ when a *linear* prime ramp $G(x) > x^{1/2+\eta}$ violates the Bost slope inequality. It cannot turn $P^2 > 0$ into an effective correspondence $E \in \mathcal{C}^+$ because of three type/sign barriers: wrong ambient space ($H^0(X_K, \mathcal{E}) \not\to \mathcal{C}^+$), linear ramp vs. quadratic $P^2$ (and $p = 2$ weight $0$ in `lsernau/grh-lean`), and Arakelov signed $H^1$ / analytic torsion (Minkowski / Yuan–Siu effectivity on an arithmetic surface requires semi-positive curvature and an upper bound on $\widehat{\deg}\,H^1$, which already presupposes $Q \ge 0$ by [Log 69, Proposition 31](69_explicit_p2_pair_geometries_and_index_theorems.md)).
>    - **Universal counterexamples to $\chi(nP) \sim \frac12 n^2 \langle P, P \rangle_{\mathrm{CC}} \to +\infty \implies$ Step 1:** Even if one *grants* an exact quadratic determinant asymptotic $\chi(nP) = \frac12 n^2 \langle P, P \rangle + O(n)$ alongside Step 2, **Step 1 fails explicitly** on both Pincer 1a (honest Euler product $L_2(s) = (1 - 2^{-s})^{-2}\prod_{p \ge 3}(1 - p^{-s})^{-1}$, giving an explicit primitive $P_* \in \mathcal{N}_a^{\mathrm{prim}}$ with $P_*^2 = +0.4640$ at $a = 0.5$ and $+0.4898$ at $a = \log 2$) and Pincer 2 (off-line quartet $\Xi_{\mathrm{def}}$ with an exact Krein Fock-determinant $\log\det_{\mathcal{K}_{\mathrm{def}}} = \frac12 n^2 \langle P, P \rangle_{\mathrm{def}}$ growing like $+1.227 \times 10^7 n^2$, zero $O(n)$ error, exact functional equation, and **zero** effective correspondence).
> 3. **Where Alpöge's effectivity *does* live (§4):** Alpöge's Bost-slope / Minkowski effectivity does its real work on the **Shimura variety $X_K$** to rule out linear prime surpluses (`SparsePrimeWindows`). Combining that output with the arithmetic square's theta-principal equivalence $4 D_\Phi \equiv H + V$ ($W * k = 0$) via [Logs 55 & 65](65_prime_windows_and_all_twisted_indicator_energies.md) proves $h^1_{\mathrm{win}}(nP) \ge 0$ and $P^2 \le 0$ directly—bypassing Step 1 on the arithmetic square altogether.
>
> All 40-digit calculations are reproduced by [verify_log71_effectivity_obstruction.py](../scripts/verify_log71_effectivity_obstruction.py).

---

## 1. Exact Degree-Preserving Equivalence, $4 D_\Phi \equiv H + V$, and Step 2

On the augmented Néron–Severi space $\mathcal{N} = \mathcal{D} \oplus \mathbb{R} H \oplus \mathbb{R} V$ with intersection form $\mathcal{I}$ from [Log 70, eqs. (1)–(2)](70_cohomological_intersection_theory_on_the_arithmetic_square.md):

1. **Numerical radical = theta-principal ideal:** A class $D = (h, \alpha, \beta)$ satisfies $\mathcal{I}(D, X) = 0$ for all $X \in \mathcal{N}$ if and only if $\alpha = -M_+(h)$, $\beta = -M_-(h)$, and $Q(h, g) = 0$ for all $g \in \mathcal{D}$, i.e., $W * h = 0$. Thus
   $$\ker(\mathcal{I}) = \bigl\{D^{\mathrm{prim}}(h) = (h, -M_+(h), -M_-(h)) : W * h = 0\bigr\}. \tag{1}$$
   Any equivalence $D \sim E$ modulo $\ker(\mathcal{I})$ preserves both ruling degrees ($D \cdot H = E \cdot H$, $D \cdot V = E \cdot V$) and all intersection numbers.

2. **Exact theta-principal equivalence $4 D_\Phi \equiv H + V \pmod{\ker\mathcal{I}}$:** For Riemann's strictly positive even kernel $\Phi(u) = \sum_{n \ge 1}(2\pi^2 n^4 e^{9u/2} - 3\pi n^2 e^{5u/2}) e^{-\pi n^2 e^{2u}} > 0$ ([Log 68 (Connes spectral), §1](68_connes_spectral_route_on_the_window_weil_form.md)), numerical verification to 40 digits gives:
   - $\Phi(0) = 0.446696900467 > 0$ and $|\Phi(1) - \Phi(-1)| = 1.385 \times 10^{-41}$ (evenness from Jacobi theta modularity),
   - $D_\Phi \cdot H = M_-(\Phi) = \frac14$ and $D_\Phi \cdot V = M_+(\Phi) = \frac14$ (error $< 10^{-40}$),
   - Since $W * \Phi = 0$, $D^{\mathrm{prim}}(\Phi) = D_\Phi - \frac14(H + V) \in \ker(\mathcal{I})$, so
     $$4 D_\Phi \equiv H + V \pmod{\ker\mathcal{I}}, \qquad \mathcal{I}(4 D_\Phi, 4 D_\Phi) = 32 M_+(\Phi) M_-(\Phi) = +2 = (H + V)^2. \tag{2}$$
   Thus the global modular identity $W * \Phi = 0$ is literally the arithmetic linear equivalence equating the strictly effective theta correspondence $4 D_\Phi$ with the ample ruling sum $H + V$.

3. **Step 2 holds unconditionally on the effective correspondence cone $\mathcal{C}^+$:** Define $\mathcal{C}^+ := \{(f, \alpha, \beta) : f \ge 0,\; \alpha \ge 0,\; \beta \ge 0\}$. For every nonzero $E \in \mathcal{C}^+$,
   $$E \cdot (H + V) = 2\int_{\mathbb{R}} \cosh(t/2)\, f(t)\,dt + \alpha + \beta > 0. \tag{3}$$
   Consequently, no nonzero $E \in \mathcal{C}^+$ can have $E \cdot H = E \cdot V = 0$ (or even $E \cdot (H + V) = 0$). **Step 2 is completely unconditional** and uses only the ruling degrees—not the prime weights or the functional equation.

---

## 2. Why Determinant Growth $\chi(nP) \sim \frac12 n^2 \langle P, P \rangle_{\mathrm{CC}} \to +\infty$ Cannot Force Step 1

In classical geometry, positive quadratic growth of an Euler characteristic produces a nonzero effective class through **one of exactly two mechanisms**—and both break on the arithmetic square unless Weil positivity (or an equivalent higher-cohomology sign theorem) is already imported:

| Mechanism Turning $P^2 > 0$ into Effectivity | Exact Required Input Beyond $\chi(nP) = \frac12 n^2 \langle P, P \rangle + o(n^2)$ | What Happens on the Arithmetic Square / in Alpöge's Determinant Construction |
| :--- | :--- | :--- |
| **1. Algebraic Surface RR** (Grothendieck–Mattuck–Tate, 1958) | **Unregularized** $h^1(nP) \ge 0$, Serre duality $h^2(nP) = h^0(K - nP)$, and finite canonical degree $h^0(2K) < \infty$. | Effective genus $g = \infty$ ([Log 66, eq. (4)](66_arakelov_intersections_and_the_weil_form.md)) makes $\chi(\mathcal{O}) = (1 - g)^2$ and $h^0(2K) = (3g - 3)^2$ diverge; any renormalized $\chi_{\mathrm{reg}}$ loses $h^1_{\mathrm{reg}} \ge 0$ ([Log 70, §2](70_cohomological_intersection_theory_on_the_arithmetic_square.md)). |
| **2a. Arakelov Minkowski / Yuan–Siu** (Gillet–Soulé 1992, Zhang 1995, Yuan 2008) | Upper bound $\widehat{\deg}\,H^1(n(P + tA)) \le o(n^2)$ (requiring generic ampleness + Bismut–Vasserot analytic torsion bound from **positive archimedean curvature** $c_1 > 0$) + decomposition $P + tA = \overline{L}_1 - \overline{L}_2$ into **arithmetically nef** bundles. | In Arakelov geometry $\widehat{\deg}\,H^1$ is a **signed** log-covolume + analytic torsion (not nonnegative!). On any arithmetic surface realizing $P^2 = -\frac12 Q(f, f)$, constructing semi-positive metrics on $\overline{P}$ already requires $Q(f, f) \ge 0$ and fails unconditionally across $\{2, 3, 5\}$ ([Log 69, Proposition 31](69_explicit_p2_pair_geometries_and_index_theorems.md)). |
| **2b. Bost Slope / Evaluation Map** (Alpöge's released proof & Huang `hexagon:2611.00833`) | Contrapositive of Bost's slope inequality on $\mathrm{ev}: \overline{\mathcal{E}} \to \overline{\mathcal{F}}$ produces $0 \neq F \in \ker(\mathrm{ev}) \subset H^0(X_K, \mathcal{E})$ when a *linear* prime ramp violates the slope bound. | **(i) Wrong section type:** $F$ is a cusp form on a fixed unitary Shimura variety $X_K$, not an effective correspondence $E \in \mathcal{C}^+$ on $\mathcal{S}$ with $E \sim_{\deg} \pm nP$. **(ii) Wrong homogeneity & prime-$2$ blindness:** Linear in $\Lambda(n)$ (and weight $0$ at $p = 2$ in `lsernau/grh-lean`), not quadratic in $C_{a, b}$ ([Log 67, §§1–2](67_alpoge_determinants_vs_log66_eq5.md)). |

---

## 3. Theorem 34 — Explicit Counterexamples to Determinant-Driven Step 1 (40-Digit Verification)

Even if one sets aside the gaps in Alpöge's released code and **assumes** an exact quadratic determinant formula $\chi(nD) = \frac12 n^2 \langle D, D \rangle + O(n)$ together with Step 2, Step 1 still fails unconditionally on both sides of the [Log 70](70_cohomological_intersection_theory_on_the_arithmetic_square.md) pincer:

**Theorem 34 (Obstruction to Determinant-Driven Effectivity).**
1. *(Counterexample 1 — Honest Euler product $L_2(s) = (1 - 2^{-s})^{-2}\prod_{p \ge 3}(1 - p^{-s})^{-1}$).* Equip $\mathcal{N}_a$ with the intersection form $\mathcal{I}_a^{(e2)}$ of $L_2(s)$. Every local positivity axiom of §1 holds identically—including Step 2 ($E \cdot (H + V) > 0$ for all nonzero $E \in \mathcal{C}^+$). Yet at $a = 0.5$ and $a = \log 2$, the lowest eigenfunction $f_*$ of $A_a^{(e2)}$ yields an explicit primitive class $P_* = (f_*, -M_+(f_*), -M_-(f_*)) \in \mathcal{N}_a^{\mathrm{prim}}$ with $P_* \cdot H = P_* \cdot V = 0$ and strictly positive square:

   | Window $a$ ($D$) | $P_* \cdot H$, $P_* \cdot V$ | $P_*^2 = \mathcal{I}_a^{(e2)}(P_*, P_*)$ | Idealized $\chi_{L_2}(n P_*)$ | True $\zeta$: $\mathcal{I}_\zeta(P_*, P_*)$ |
   | :--- | :---: | :---: | :---: | :---: |
   | $0.5$ ($D = 32$) | $5.9 \times 10^{-42},\; 6.2 \times 10^{-42}$ | **$+0.4640237026 > 0$** | $+0.116006\,n^2 \to +\infty$ | $-0.01986365 < 0$ |
   | $\log 2$ ($D = 40$) | $-1.3 \times 10^{-41},\; -1.2 \times 10^{-41}$ | **$+0.4898258191 > 0$** | $+0.122456\,n^2 \to +\infty$ | $-0.00016359 < 0$ |

   Because Step 2 holds identically for $L_2(s)$, **no positive multiple of $\pm P_*$ can have a nonzero effective representative up to any degree-preserving equivalence.** Hence **Step 1 is false** for $L_2(s)$: any determinant representation $\chi_{L_2}(n P_*) = \widehat{\deg}\,H^0 - \widehat{\deg}\,H^1 + \widehat{\deg}\,H^2 \sim +c n^2 \to +\infty$ must absorb the $+c n^2$ growth into $-\widehat{\deg}\,H^1(n P_*) \to +\infty$ (violating $h^1 \ge 0$) or into a failure of duality / $h^0(2K) < \infty$.
   - *Exact arithmetic reason $L_2$ fails while $\zeta$ passes:* $L_2(s)$ breaks the theta-principal equivalence (2):
     $$(W_\zeta * \Phi)(0) = 0, \qquad \text{whereas} \qquad (W_{L_2} * \Phi)(0) = -2\sum_{k \ge 1} \frac{\log 2}{2^{k/2}}\,\Phi(k\log 2) = -0.001344606207 \neq 0.$$
2. *(Counterexample 2 — Exact Krein determinant with global functional equation and zero $O(n)$ error).* On the off-line quartet deformation $\Xi_{\mathrm{def}}$ of [Log 70, §3](70_cohomological_intersection_theory_on_the_arithmetic_square.md) (which satisfies exact global functional equation $\Xi_{\mathrm{def}}(-z) = \Xi_{\mathrm{def}}(z)$, exact $W_{\mathrm{def}} * \Phi_{\mathrm{def}} = 0$, exact Step 2, and exact Krein Poincaré duality on $\mathcal{K}_{\mathrm{def}}$), the regularized Fock/heat determinant
   $$\chi_{\mathrm{Krein}}(n D_f) := \log\det_{\mathcal{K}_{\mathrm{def}}}\!\exp\!\left(-\frac12 n^2 \widehat{f}(D_{\mathrm{Krein}})\,\widehat{f}(D_{\mathrm{Krein}})^\dagger\right) = \frac12 n^2 \langle D_f, D_f \rangle_{\mathrm{def}}$$
   satisfies the exact quadratic determinant identity with **zero** $O(n)$ error. Yet on the explicit real even primitive test $f$ of [Log 70, §3](70_cohomological_intersection_theory_on_the_arithmetic_square.md), $\chi_{\mathrm{Krein}}(n P_{\mathrm{def}}) = +1.22735 \times 10^7\, n^2 \to +\infty$, while Step 2 forbids any nonzero effective representative $E \sim_{\deg} \pm n P_{\mathrm{def}}$. The positive determinant growth comes purely from the signed $(1, 1)$ hyperbolic Krein block of the off-line quartet, not from effective sections. $\square$

---

## 4. What This Means for the Operator Program

Theorem 34 draws a sharp line between the two ways of using determinant methods:

1. **Direct determinant $\to$ Step 1 (effectivity on the arithmetic square):** **Blocked.** Knowing a signed determinant $\chi(nP) \sim \frac12 n^2 \langle P, P \rangle \to +\infty$—even with the exact $p = 2$ cross term $+\frac{\log 2}{\sqrt{2}}$ and even with exact global functional equation—does **not** produce an effective correspondence $E \in \mathcal{C}^+$. Turning that determinant growth into Step 1 requires an independent **higher-cohomology nonnegativity / vanishing theorem** ($h^1(nP) \ge 0$ or $\widehat{\deg}\,H^1 \le o(n^2)$ plus Serre duality and finite-genus control) that simultaneously rules out Counterexample 1 (using $W * \Phi = 0$) and Counterexample 2 (using the exact multiplicity-$1$ Euler product of $\mathbb{Z}$).
2. **Where Alpöge's effectivity *actually* enters (and works):** Alpöge's Bost-slope / Minkowski determinant argument already performs a genuine effectivity/vanishing step—**on the unitary Shimura variety $X_K$**, not on the arithmetic square $\mathcal{S}$—to prove the linear prime-ramp bound `SparsePrimeWindows`. Feeding that bound together with the arithmetic square's theta-principal equivalence $4 D_\Phi \equiv H + V$ ($W * k = 0$) into [Logs 55 & 65](65_prime_windows_and_all_twisted_indicator_energies.md) proves $h^1_{\mathrm{win}}(nP) \ge 0 \implies P^2 \le 0 \implies n_+(\mathcal{I}_a) = 1$ directly, closing to the self-adjoint Hilbert–Pólya dilation generator $D$ in [`PrimeDilationFromWindows.lean`](../Lean/HilbertPolya/PrimeDilationFromWindows.lean#L68) without needing Step 1 on the arithmetic square.
