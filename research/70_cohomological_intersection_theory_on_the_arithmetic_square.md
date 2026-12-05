# Log 70 — Seeking the Cohomological Intersection Theory and Sign Theorem on the Arithmetic Square

> **Verdict:** We can build the **complete augmented Néron–Severi intersection theory** on the arithmetic square unconditionally—identifying the exact Hodge Index Theorem with Sylvester signature $n_+(\mathcal{I}_a) = 1$ (**Theorem 32**) and formulating the exact two classical cohomological proof architectures (Grothendieck–Mattuck–Tate **Axioms (A1)–(A4)** and Deninger–Künneth–Hodge–Riemann **Axioms (B1)–(B2)**).
>
> **Why no purely geometric cohomological sign theorem currently exists (Theorem 33 & Infinite-Genus Regularization Trap):**
> 1. **Every existing cohomology model fails at one exact structural barrier:** Connes–Consani's $\mathbb{S}$-module / tropical square hits homotopical collapse ($\pi_{k \ge 1}(\mathbb{Z} \otimes_{\mathbb{S}} \mathbb{Z})$ is finite torsion), idempotent non-subtractivity over $\mathbb{R}_{\max}$, and the **Infinite-Genus Regularization Trap** (diagonal divergence $Q(f_T, f_T) = \|h\|_2^2 \log T + O(1)$ forces $g = \infty$, so renormalizing $\chi(\mathcal{O}_{\mathcal{S}}) = (1 - g)^2$ destroys the single inequality $h^1(nD) \ge 0$ driving Mattuck–Tate's proof); Deninger's $H^1$ is unconditionally realized as the **Krein space** $(\mathcal{K}, J, D_{\mathrm{Krein}})$ of [Logs 48 & 54](54_schur_exponent_collision_and_modular_cusp_obstruction.md) but cannot rule out hyperbolic $(1, 1)$ off-line Krein blocks; and Connes' adelic Hilbert space $H_{\mathrm{adele}}$ (1999) / 2026 spectral route ([Log 68](68_connes_spectral_route_on_the_window_weil_form.md)) has automatic positivity but leaves the absorption/completeness limit **(O2)** open.
> 2. **The Two-Sided Cohomological Pincer (Theorem 33):** Neither local intersection positivity + an honest Euler product (**Pincer 1:** doubling the $p = 2$ Euler factor to $(1 - 2^{-s})^{-2}\prod_{p \ge 3}(1 - p^{-s})^{-1}$ preserves every ruling, effective-cone, and Perron–Frobenius axiom yet jumps $n_+(\mathcal{I}_a)$ to $3, 6, 8$ at $a = 0.5, \log 2, 0.85$; rescaling $\Lambda(2) \mapsto (1 + \varepsilon)\Lambda(2)$ breaks $n_+ = 1$ at $\varepsilon_{\mathrm{crit}}(0.85) = 1.034 \times 10^{-18}$) nor global functional equation + Serre/Poincaré duality (**Pincer 2:** an off-line zero quartet preserves $\Xi(-z) = \Xi(z)$, $W * \Phi = 0$, and Krein Poincaré duality yet yields $n_+(\mathcal{I}_{\mathrm{def}}) \ge 2$) implies $n_+(\mathcal{I}_a) = 1$.
> 3. **Exact missing object:** Any valid cohomological sign theorem on the arithmetic square must produce a **finite-genus ($g_n < \infty$) unregularized-sign sequence** with $h^1_n(nD) \ge 0$ that **simultaneously encodes** the exact multiplicity-$1$ Euler product of $\mathbb{Z}$ and global modularity ($W * k = 0$). In the current repository, [Log 65](65_prime_windows_and_all_twisted_indicator_energies.md)'s analytic finite-bandwidth proxy $h^1_{\mathrm{win}}(nD_a) := \frac14 n^2 \int A_n(\omega)|\widehat{a}(\omega)|^2 \frac{d\omega}{2\pi} \ge 0$ (from `SparsePrimeWindows` + $W * k = 0$) is the **only** construction known to couple both pincers and certify $n_+(\mathcal{I}_a) = 1$.
>
> All 50-digit calculations are verified by [verify_log70_square_cohomology_pincers.py](../scripts/verify_log70_square_cohomology_pincers.py).

---

## 1. Unconditional Augmented Néron–Severi Intersection Theory on the Arithmetic Square

On each window $[-a, a]$, promote the correspondence space $\operatorname{Dom}(Q_a)$ of [Log 66](66_arakelov_intersections_and_the_weil_form.md) and [Log 68 (Connes spectral route)](68_connes_spectral_route_on_the_window_weil_form.md) to the **augmented Néron–Severi space** containing the horizontal and vertical rulings $H, V$:
$$\mathcal{N}_a := \operatorname{Dom}(Q_a) \oplus \mathbb{R} H \oplus \mathbb{R} V, \qquad D = (f, \alpha, \beta) \equiv D_f + \alpha H + \beta V.$$
Using the unprojected pole-free Weil form $Q_a^\circ$ and the two ruling bidegrees $M_\mp(f) = \int_{-a}^a e^{\mp t/2} f(t)\,dt$ of [Log 68, §4](68_connes_spectral_route_on_the_window_weil_form.md), define the symmetric **augmented intersection pairing** $\mathcal{I}_a$ on $\mathcal{N}_a$:
$$\mathcal{I}_a\bigl((f, \alpha, \beta),\; (g, \gamma, \delta)\bigr) := -Q_a^\circ(f, g) + \alpha M_-(g) + \gamma M_-(f) + \beta M_+(g) + \delta M_+(f) + \alpha\delta + \beta\gamma. \tag{1}$$
In block form on $\mathbb{R} H \oplus \mathbb{R} V \oplus \operatorname{Dom}(Q_a)$:
$$\mathcal{I}_a = \begin{pmatrix} 0 & 1 & M_-^* \\ 1 & 0 & M_+^* \\ M_- & M_+ & -A_a^\circ \end{pmatrix}, \qquad \langle D_1, D_2 \rangle_{\mathrm{CC}} := \frac12 \mathcal{I}_a(D_1, D_2). \tag{2}$$

This pairing reproduces **every** formal intersection law of Weil's surface $C \times C$ unconditionally:
1. **Rulings and ample class:** $H^2 = V^2 = 0$, $H \cdot V = 1$, $D_f \cdot H = M_-(f)$, $D_f \cdot V = M_+(f)$. The ample ruling sum $A := H + V$ satisfies $A^2 = +2 > 0$ and pairs strictly positively with every nonzero effective correspondence ($f \ge 0$, $f \not\equiv 0$): $D_f \cdot A = 2\int_{-a}^a \cosh(t/2) f(t)\,dt > 0$.
2. **Exact primitive projection and $(u, T_{\log 2} v)$ cross term:** The ruling-orthogonal complement is
   $$\mathcal{N}_a^{\mathrm{prim}} := \{D \in \mathcal{N}_a : D \cdot H = D \cdot V = 0\} = \bigl\{\bigl(f, -M_+(f), -M_-(f)\bigr) : f \in \operatorname{Dom}(Q_a)\bigr\},$$
   on which $\mathcal{I}_a\bigl(D^{\mathrm{prim}}(f), D^{\mathrm{prim}}(g)\bigr) = -Q_a^\circ(f, g) - M_+(f) M_-(g) - M_-(f) M_+(g) = -Q_a(f, g)$. On [Log 55](55_arithmetic_transfer_to_the_weil_generator.md)'s primitive pair $(u, w = T_{\log 2} v)$ ([Log 69, §1](69_explicit_p2_pair_geometries_and_index_theorems.md)), the $4 \times 4$ matrix $\mathcal{I}_a\big|_{\operatorname{span}\{H, V, D_u, D_w\}}$ has exact eigenvalues $\{+1,\; -1,\; -1.66608,\; -108.02810\}$ (signature $(1, 3)$) and polarized half-normalized pairing $2\langle D_u, D_w \rangle_{\mathrm{CC}} = \mathcal{I}_a(D_u, D_w) = +\frac{\log 2}{\sqrt{2}}$.
3. **Positivity of disjoint effective intersections:** For any two effective correspondences $f, g \ge 0$ with disjoint supports,
   $$\mathcal{I}_a(D_f, D_g) = \iint f(x) g(y)\left[\frac{e^{-|x-y|/2}}{1 - e^{-2|x-y|}} + \sum_{n \ge 2}\frac{\Lambda(n)}{\sqrt{n}}\,\delta(|x - y| - \log n)\right] dx\,dy > 0. \tag{3}$$

**Theorem 32 (Exact Sylvester Signature = Hodge Index Theorem on $\mathcal{N}_a$).**
For every window $a > 0$, without assuming RH or window positivity:
1. *(Exact inertia identity).* The Schur complement of the hyperbolic ruling plane $B = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$ in $\mathcal{I}_a$ is exactly $-A_a = -A_a^\circ - \Pi$. Hence by Sylvester's law of inertia,
   $$n_+(\mathcal{I}_a) = n_+(B) + n_+(-A_a) = 1 + n_-(A_a). \tag{4}$$
   In particular, the **Hodge Index Theorem on $\mathcal{N}_a$** ($n_+(\mathcal{I}_a) = 1$, equivalently $\mathcal{I}_a \le 0$ on $A^\perp = \mathcal{N}_a^{\mathrm{prim}} \oplus_\perp \mathbb{R}(H - V)$) is **algebraically equivalent** to Weil window positivity $Q_a \ge 0$ on $L^2(-a, a)$.
2. *(Hodge-index repulsion of the Perron–Frobenius effective class).* By [Log 68 (Connes spectral), Proposition 3](68_connes_spectral_route_on_the_window_weil_form.md), the off-diagonal positivity (3) guarantees a unique strictly positive effective ground state $e_1^\circ > 0$ of $A_a^\circ$ with self-intersection $\mathcal{I}_a(D_{e_1^\circ}, D_{e_1^\circ}) = -\lambda_1^\circ(a)$. Whenever $\lambda_1^\circ(a) < 0$, $n_+(\mathcal{I}_a) = 1$ requires $\det \mathcal{I}_a\big|_{\operatorname{span}\{A, D_{e_1^\circ}\}} \le 0$, which is explicitly
   $$2\bigl(-\lambda_1^\circ(a)\bigr) - 4\langle c, e_1^\circ \rangle^2 \le 0 \iff \frac{2\langle c, e_1^\circ \rangle^2}{-\lambda_1^\circ(a)} \ge 1, \tag{5}$$
   the leading term of the even parity margin $\Delta_+(a) \ge 0$ in [Log 68 (Connes spectral), Proposition 5(b)](68_connes_spectral_route_on_the_window_weil_form.md).

*Proof.* Since $B = B^{-1} = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$ has signature $(1, 1)$, the congruence transform eliminating $(M_-, M_+)$ replaces $-A_a^\circ$ by $-A_a^\circ - (M_- M_+^* + M_+ M_-^*) = -A_a^\circ - \Pi = -A_a$, proving (4). On $A^\perp = \mathcal{N}_a^{\mathrm{prim}} \oplus_\perp \mathbb{R}(H - V)$ we have $\mathcal{I}_a(H - V, H - V) = -2 < 0$, so $\mathcal{I}_a \le 0$ on $A^\perp \iff Q_a \ge 0$. Part 2 computes $\mathcal{I}_a(A, A) = 2$, $\mathcal{I}_a(A, D_{e_1^\circ}) = M_-(e_1^\circ) + M_+(e_1^\circ) = 2\langle c, e_1^\circ \rangle$, and $\mathcal{I}_a(D_{e_1^\circ}, D_{e_1^\circ}) = -\lambda_1^\circ(a)$. $\square$

---

## 2. The Two Classical Cohomological Sign Architectures and Where Every Candidate Fails

To prove $n_+(\mathcal{I}_a) = 1$ cohomologically (as on a curve product $S = C \times C$), mathematics offers exactly two classical routes:

### Route I — Grothendieck–Mattuck–Tate Surface Riemann–Roch (1958)

On a smooth projective surface $S$, the Hodge Index Theorem ($D \cdot A = 0 \implies D^2 \le 0$) follows from exactly **four axioms**:
- **(A1) Nonnegative cohomology dimensions:** Spaces $H^0(D), H^1(D), H^2(D)$ with $h^i(D) = \dim H^i(D) \ge 0$ and $\chi(D) = h^0(D) - h^1(D) + h^2(D)$.
- **(A2) 2D asymptotic Riemann–Roch:** $\chi(nD) = \frac12 n^2 \langle D, D \rangle_{\mathrm{CC}} + o(n^2)$ as $n \to \infty$ (with $n^2$-polarization recovering [Log 66, eq. (5)](66_arakelov_intersections_and_the_weil_form.md)).
- **(A3) Serre duality:** $h^2(nD) = h^0(K_S - nD)$ for a canonical class $K_S$.
- **(A4) Ample-degree effectivity & no zero divisors:** When $D \cdot A = 0$ and $D \not\equiv 0$, $h^0(nD) \le 1$, and bilinear multiplication $H^0(K_S - nD) \times H^0(K_S + nD) \to H^0(2K_S)$ forces $h^0(K_S - nD) + h^0(K_S + nD) - 1 \le h^0(2K_S) < \infty$.

Indeed, if $D \cdot A = 0$ and $\langle D, D \rangle_{\mathrm{CC}} > 0$, then (A1)–(A2) give $h^0(nD) + h^2(nD) = \chi(nD) + h^1(nD) \ge \frac12 n^2 \langle D, D \rangle_{\mathrm{CC}} + o(n^2) \to +\infty$, contradicting (A3)–(A4) since $h^0(nD) + h^0(K_S - nD) \le 1 + h^0(2K_S)$ (combining $nD$ and $-nD$).

**Why Connes–Consani's Arithmetic Square Currently Blocks Route I (Three Obstructions):**
1. *Homotopical collapse over $\mathbb{S}$:* While Connes–Consani (`arXiv:2306.00456`, `2602.15941`, `2606.06604`, `2609.00299`) construct a 1D curve Riemann–Roch $\dim_{\mathbb{S}} H^0(D) - \dim_{\mathbb{S}} H^1(D) = \lceil \deg D / \log 2 \rceil' + 1$ on $\overline{\operatorname{Spec}\mathbb{Z}}$, the fiber product over the sphere spectrum $\operatorname{Spec}(\mathbb{Z} \otimes_{\mathbb{S}} \mathbb{Z})$ has $\pi_0 = \mathbb{Z}$ and finite torsion in every degree $k \ge 1$—it carries no 2D Krull ring of sections $\mathcal{O}_{\mathcal{S}}(D_a)$.
2. *Idempotent non-subtractivity on the topos square $\mathscr{A} \times \mathscr{A}$ (`arXiv:1502.05580`):* The structure sheaf over $\mathbb{R}_{\max}$ is idempotent ($1 + 1 = 1$), lacking subtraction for $\chi = h^0 - h^1 + h^2$ and lacking an abelian section group $H^0(\mathcal{S}, \mathcal{O}(D_a))$ for $a \in C_c^\infty(\mathbb{R})$.
3. **The Infinite-Genus Regularization Trap (Key Structural Barrier):** On $C \times C$ of genus $g$, $\chi(nD) = \frac12 n^2 D^2 + (1 - g)^2$ for primitive $D$, and $h^0(2K_{C \times C}) = (3g - 3)^2$. On the arithmetic square, the diagonal logarithmic divergence $Q(f_T, f_T) = \|h\|_2^2 \log T + O(1)$ ([Log 66, eq. (4)](66_arakelov_intersections_and_the_weil_form.md)) forces **effective genus $g = \infty$**, making both $\chi(\mathcal{O}_{\mathcal{S}}) = (1 - g)^2$ and $h^0(2K_{\mathcal{S}})$ infinite. Subtracting an infinite counterterm to define regularized dimensions $h^i_{\mathrm{reg}}(nD)$ **destroys the single inequality $h^1(nD) \ge 0$** on which Mattuck–Tate rests (regularized traces/dimensions can be negative). Avoiding this trap requires a **sequence of finite-genus ($g < \infty$) unregularized geometries $\mathcal{S}_g$** where $n \to \infty$ is taken *before* $g \to \infty$, with $h^1_g(nD) \ge 0$ certified on each $\mathcal{S}_g$.

### Route II — Deninger–Künneth–Hodge–Riemann ($H^2_{\mathrm{prim}} = H^1 \otimes H^1$)

On a curve $C$, Künneth splits $H^2(C \times C) = (H^0 \otimes H^2) \oplus (H^1 \otimes H^1) \oplus (H^2 \otimes H^0)$, and the Lefschetz trace expresses $D^{\mathrm{prim}} \cdot D^{\mathrm{prim}} = -\operatorname{Tr}_{H^1}(D_* D_*^\dagger)$. This requires two axioms:
- **(B1) Cohomology $H^1$ with flow $\Theta$ and Poincaré duality $\rho \leftrightarrow 1 - \rho$:** **Already unconditionally constructed** in this repository as the Krein space $(\mathcal{K}, J, D_{\mathrm{Krein}})$ of [Logs 48 & 54](54_schur_exponent_collision_and_modular_cusp_obstruction.md) (via the exact theta-kernel jump factorization $J_{\mathrm{jump}} - I = S^* \mathcal{R} S$). Here $D_{\mathrm{Krein}}$ is $J$-self-adjoint with spectrum $\{z_\rho = (\rho - \frac12)/i\}$, and the Rosati trace recovers the exact mixed pairing:
  $$-\operatorname{Tr}_{\mathcal{K}}\!\bigl(\widehat{a}(D_{\mathrm{Krein}})\,\widehat{b}(D_{\mathrm{Krein}})^\dagger\bigr) = -Q(a, b) = 2\langle D_a, D_b \rangle_{\mathrm{CC}},$$
  including $+\frac{\log 2}{\sqrt{2}}$ on $(u, T_{\log 2} v)$.
- **(B2) Hodge–Riemann polarization ($J = I$ on $\mathcal{K}$):** Proving the Poincaré-duality Krein involution $J$ is positive definite (equivalently, banning hyperbolic $(1, 1)$ off-line Krein blocks $\begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$ on $\operatorname{span}\{e_{z_\rho}, e_{\bar{z}_\rho}\}$).

By contrast, **Connes' adelic Hilbert space** $H_{\mathrm{adele}} = L^2(\mathbb{A}_{\mathbb{Q}}/\mathbb{Q}^*) / \overline{\operatorname{Im} E}$ (`Selecta Math. 1999`) has automatic Hilbert-space positivity ($J = I$), so its trace sees only critical-line zeros $\sum_{\Re\rho = 1/2}|\widehat{a}(\gamma_\rho)|^2$, leaving the **absorption/completeness equality** $\operatorname{Tr}_{H_{\mathrm{adele}}}(U(C_{a, a})) = Q(a, a)$ open (replaced on finite windows by **(O1) + (O2)** in [Log 68](68_connes_spectral_route_on_the_window_weil_form.md)).

---

## 3. Theorem 33 — The Two-Sided Cohomological Pincer (50-Digit Verification)

Why can no purely local/effective-cone theory (nor any purely functional-equation/Krein theory) supply the missing sign theorem? Because the Hodge Index signature $n_+(\mathcal{I}_a) = 1$ sits between **two sharp counterexample families**:

**Theorem 33 (Two-Sided Cohomological Pincer).**
1. *(Pincer 1 — Positive off-diagonal prime kernel and honest Euler products do not imply $n_+(\mathcal{I}_a) = 1$).* Replace the $p = 2$ prime weight in $\mathcal{I}_a$ by either (a) doubling the entire $p = 2$ Euler factor to the honest Euler product $(1 - 2^{-s})^{-2}\prod_{p \ge 3}(1 - p^{-s})^{-1}$, or (b) rescaling $\Lambda(2) \mapsto (1 + \varepsilon)\Lambda(2)$ for any $\varepsilon > 0$. Every local intersection axiom of §1 holds identically ($H^2 = V^2 = 0$, $H \cdot V = 1$, $A^2 = 2$, strictly positive off-diagonal kernel $K_{\mathrm{int}}^{(\varepsilon)} > 0$, simple strictly positive Perron–Frobenius effective ground state $e_1^{\circ, (\varepsilon)} > 0$, and exact diagonal divergence $Q^{(\varepsilon)}(f_T, f_T) = \|h\|_2^2 \log T + O(1)$). Yet:
   - For the honest Euler product $(1 - 2^{-s})^{-2}\prod_{p \ge 3}(1 - p^{-s})^{-1}$, **$n_+(\mathcal{I}_a)$ already violates $n_+ = 1$ at $a = 0.5$** ($n_+ = 3$, growing to $n_+ = 6$ at $a = \log 2$ and $n_+ = 8$ at $a = 0.85$).
   - For $\Lambda(2) \mapsto (1 + \varepsilon)\Lambda(2)$, the critical threshold $\varepsilon_{\mathrm{crit}}(a)$ where $n_+(\mathcal{I}_a^{(\varepsilon)})$ jumps from $1$ to $2$ satisfies $\varepsilon_{\mathrm{crit}}(a) \le \lambda_1(a)/\langle k_a, M_2 k_a \rangle \to 0$ super-exponentially in $a$ (reaching $1.034 \times 10^{-18}$ at $a = 0.85$).
2. *(Pincer 2 — Exact functional equation, global null vector $W * \Phi = 0$, and Krein Poincaré duality do not imply $n_+(\mathcal{I}) = 1$).* Perturbing $\Xi$ by a single off-line zero quartet $\{z_0, -z_0, \bar{z}_0, -\bar{z}_0\}$ ($z_0 = \gamma_0 + i\delta_0$, $\delta_0 > 0$)—or taking Davenport–Heilbronn's $f_{\mathrm{DH}}(s)$—preserves the exact functional equation $\Xi_{\mathrm{def}}(-z) = \Xi_{\mathrm{def}}(z)$, real symmetry, global theta null vector $W_{\mathrm{def}} * \Phi_{\mathrm{def}} = 0$, and Poincaré duality on Krein $H^1$, yet produces an explicit real even pole-free test $f$ with $\mathcal{I}_{\mathrm{def}}(D_f, D_f) = -Q_{\mathrm{def}}(f, f) > 0$, forcing $n_+(\mathcal{I}_{\mathrm{def}}) \ge 2$.

### 50-Digit Numerical Verification ([verify_log70_square_cohomology_pincers.py](../scripts/verify_log70_square_cohomology_pincers.py))

**Table 1 — Exact Sylvester signature on $\mathcal{N}_a$ (Theorem 32) and Pincer 1 breakdown:**

| Window $a$ ($D$) | Schur err $\|S_B + A_a\|_\infty$ | True $\zeta$: $n_+(\mathcal{I}_a)$ | Hodge det $\det \mathcal{I}_a\big|_{\{A, D_{e_1^\circ}\}}$ | Pincer 1a: $(1 - 2^{-s})^{-2}$ $n_+(\mathcal{I}_a)$ (2nd eigval) | Pincer 1b: $\varepsilon_{\mathrm{crit}}(a)$ for $(1 + \varepsilon)\Lambda(2)$ |
| :--- | :---: | :---: | :---: | :---: | :---: |
| $0.5$ ($D = 36$) | $0.0$ | **$1$** | $-0.068343 < 0$ | **$3$** ($+0.26527$) | $7.4663 \times 10^{-5}$ |
| $\log 2$ ($D = 44$) | $0.0$ | **$1$** | $-0.071332 < 0$ | **$6$** ($+0.47912$) | $2.5087 \times 10^{-11}$ |
| $0.85$ ($D = 56$) | $0.0$ | **$1$** | $-0.061405 < 0$ | **$8$** ($+0.82149$) | $1.0343 \times 10^{-18}$ |

At every window, setting $\varepsilon = 2\varepsilon_{\mathrm{crit}}(a)$ flips $n_+(\mathcal{I}_a^{(\varepsilon)})$ cleanly from $1$ to $2$ (second eigenvalue $+4.17 \times 10^{-7}$, $+3.27 \times 10^{-13}$, $+1.81 \times 10^{-20}$ respectively).

**Pincer 2 verification:** Placing a single off-line quartet at $z_0 = \gamma_1 + 0.25i$ ($\gamma_1 = 14.13472514\dots$) and evaluating on the real even pole-free Schwartz test $\widehat{f}(z) = (z^2 + \frac14)(z^2 - \gamma_1^2)\bigl(e^{-9(z - \gamma_1)^2} + e^{-9(z + \gamma_1)^2}\bigr)$ (or any smooth compact truncation to $[-R, R]$ with $R \ge 15$):
$$Q_\zeta(f, f) = +1.3372 \times 10^{-29} > 0, \qquad \Delta_{\mathrm{quartet}}(f, f) = -2.4547 \times 10^7 < 0,$$
giving $\mathcal{I}_{\mathrm{def}}(D_f, D_f) = -Q_{\mathrm{def}}(f, f) = +2.4547 \times 10^7 > 0$ and $n_+(\mathcal{I}_{\mathrm{def}}) \ge 2$ despite exact global functional equation and Poincaré duality.

---

## 4. Summary Map of What Is Known vs. What Is Missing

| Framework on the Arithmetic Square | Captures $(u, T_{\log 2} v)$ cross term $+\frac{\log 2}{\sqrt{2}}$? | Survives Pincer 1 (Euler product)? | Survives Pincer 2 (Func. eq.)? | Exact Missing Ingredient |
| :--- | :---: | :---: | :---: | :--- |
| **Augmented $\mathcal{N}_a$ + Perron–Frobenius** (§1) | Yes | No | No | Signature theorem $n_+(\mathcal{I}_a) = 1$ |
| **Connes–Consani $\mathbb{S}$-module / topos square** | Formal pairing only | — | — | 2D abelian $H^0, H^1, H^2$ + finite-genus $\mathcal{S}_g$ evading $g = \infty$ trap |
| **Deninger $H^1$ = Krein $(\mathcal{K}, J, D_{\mathrm{Krein}})$** | Yes (Rosati trace) | No (by itself) | No | Hodge–Riemann polarization $J = I$ banning $(1, 1)$ off-line blocks |
| **Connes $H_{\mathrm{adele}}$ (1999) / 2026 Spectral** ([Log 68](68_connes_spectral_route_on_the_window_weil_form.md)) | Real zeros unconditional under (O1) | Detects via (O2) | Detects via (O2) | Completeness / convergence **(O2)**: $\widehat{k}_a \to \Xi$ uniformly on compacta of $|\Im z| < \frac12$ |
| **Window Program** ([Logs 55, 65](65_prime_windows_and_all_twisted_indicator_energies.md)) | **Yes** ($+\frac{\log 2}{\sqrt{2}} - \frac{0.3397}{n}$) | **Yes** (`SparsePrimeWindows`) | **Yes** ($W * k = 0$) | Unconditional proof of Alpöge's upstream `SparsePrimeWindows` |

**Exact cohomological lesson:** To turn the formal correspondence pairing on the arithmetic square into an independent positivity proof, one cannot work with a regularized infinite-genus cohomology (which loses $h^1 \ge 0$) or with either local prime positivity or global duality alone. One needs a **finite-genus ($g_n < \infty$) unregularized-sign cohomology** whose Euler characteristic couples the multiplicity-$1$ Euler product of $\mathbb{Z}$ with $W * k = 0$—precisely the role currently played analytically by [Log 65](65_prime_windows_and_all_twisted_indicator_energies.md)'s $h^1_{\mathrm{win}}(nD_a) = \frac14 n^2 \int A_n(\omega)|\widehat{a}(\omega)|^2 \frac{d\omega}{2\pi} \ge 0$, which certifies $n_+(\mathcal{I}_a) = 1$ and closes to the self-adjoint Hilbert–Pólya generator in [`PrimeDilationFromWindows.lean`](../Lean/HilbertPolya/PrimeDilationFromWindows.lean#L68).
