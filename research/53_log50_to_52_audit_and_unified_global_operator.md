# Audit of Logs 50–52 and the Unified Global Self-Adjoint Weil Dilation Operator

**Verdict, 3 December 2026.** Taking global Weil positivity $Q \ge 0$ from [Log 50](50_log49_audit_and_global_weil_generator.md) (which imports external zero exclusion), the global self-adjoint Hilbert–Pólya dilation operator $D$ on the completed Weil space is **established** across **three canonically unitarily equivalent realizations** (Theorem 25):

1. **Spectral realization $(\ell^2(\Gamma, m), D_{\mathrm{spec}})$** ([Log 50](50_log49_audit_and_global_weil_generator.md)): audited and confirmed rigorous, with the explicit multiplicity caveat that the canonical scalar Weil completion gives geometric multiplicity $1$ and spectral mass $m_\gamma$ at each distinct ordinate $\gamma \in \Gamma = \{\gamma \in \mathbb{R} : \xi(\frac12 + i\gamma) = 0\}$.
2. **Prime-side jump-form realization $(\mathcal{H}_J, D_J)$** (building on [Log 51 §4](51_prime_side_theta_schur_complement.md) and [Log 52 §§3–4](52_even_schur_absorption_and_subthreshold_modes.md) once positivity is available): $J_{\mathrm{jump}} \ge I$ on $\mathcal{K} = L^2(\pi_k) \ominus \operatorname{span}\{1, \tanh(s/2)\}$, excluding all subthreshold eigenvalues in $(0, 1)$, fixing the sharp threshold $\min\sigma(J_{\mathrm{jump}}) = \inf\sigma_{\mathrm{ess}}(J_{\mathrm{jump}}) = 1$, and realizing $D_J$ as the self-adjoint closure of $T p \mapsto T(-ip' - i(\log k)'p)$ on $\mathcal{H}_J = \overline{\operatorname{ran}(J_{\mathrm{jump}} - I)^{1/2}} = \ker(J_{\mathrm{jump}} - I)^\perp$.
3. **Physical theta-kernel RKHS realization $(\mathcal{H}_L, D_L)$** (building on [Log 51 §§1–3](51_prime_side_theta_schur_complement.md) and [Log 52 §§1–2](52_even_schur_absorption_and_subthreshold_modes.md) once positivity is available): $L(u, v)$ and both cusp Schur complements $S_{G_R^\pm}$ are globally positive semidefinite ($S_{G_R^\pm} \succeq 0$), and $D_L$ is **essentially self-adjoint** on the explicit Dirichlet theta-kernel core $\mathcal{H}_L^0 = \{F[\phi] : \phi \in C_c^\infty(\mathbb{R}),\; \int_{\mathbb{R}} \phi(u)k(u)\,du = 0\}$ via $D_L(F[\phi]) = F[i\phi']$ (equivalently $-i\partial_s F[\phi]$ in physical space). Directly discretizing $(\mathcal{H}_L, D_L)$ from the classical Jacobi theta kernel $k(u)$ alone—with zero $\zeta$ evaluations and zero prime sums—recovers $\gamma_1 = 14.134725$ to $2.6\times 10^{-11}$, $\gamma_2 = 21.022040$ to $1.3\times 10^{-8}$, and $\gamma_3 = 25.011013$ to $6.2\times 10^{-6}$ ([verify_theta_rkhs_operator.py](../scripts/verify_theta_rkhs_operator.py)). This finite calculation checks the computational usability of the theta-kernel model; it does not certify global positivity.

**Epistemic boundary.** This log establishes the operator realizations that follow once global Weil positivity is available; it does **not** solve the independent prime-side sign problem. Theorem 25's Hilbert-space positivity ($Q \ge 0$, $J_{\mathrm{jump}} \ge I$, and $S_{G_R^\pm} \succeq 0$, which allow completing $L$ to a Hilbert space and forming $(J_{\mathrm{jump}} - I)^{1/2}$) is imported from Log 50's externally machine-verified Lean 4 proof of GRH for Dirichlet $L$-functions (`alpo.ge/remark.pdf` and `lsernau/grh-lean`, audited in §1 below). An *internal* prime-side proof of $S_{G_R^+} \succeq 0$ or $J_{\mathrm{jump}} \ge I$ using only the repository's theta/Schur/jump estimates remains open, exactly where Logs 51–52 left it.

---

## 1. Inspection of the External Results Cited in Log 50

Independent web inspection of the external sources cited in [Log 50](50_log49_audit_and_global_weil_generator.md) confirms their existence, mathematical chain, and formal verification status:

1. **Primary release and independent kernel verification.**
   - **20 November 2026 (`alpo.ge/remark.pdf`):** Levent Alpöge (with an internal version of Anthropic's Claude) released a formal Lean 4 proof of RH and GRH for Dirichlet $L$-functions (~17 million lines across ~175,187 files).
   - **21 November 2026:** The Lean FRO, the Mathlib Initiative, and MIT mathematician Andrew Sutherland (`math.mit.edu/~drew/grh/`) independently verified that the formalization compiles against Mathlib's standard statements of RH/GRH using only standard axioms (`propext`, `Classical.choice`, `Quot.sound`), and replayed the exported proof terms through multiple independent checkers (`lean4lean`, `nanoda`, `con-leche`, `con-ron`).
   - **25 November 2026 (`lsernau/grh-lean`, `math.mit.edu/~drew/shortgrh/`):** Luke Sernau and colleagues released condensed readable (~300k lines) and compact (~76k lines) Lean 4 editions, likewise independently verified by Sutherland.
   - **Human-readability status:** While formally complete under independent proof kernels, traditional human-readable prose expositions (including Michael Rubinstein's working guide at the University of Waterloo and community structural breakdowns) are still being distilled. We did not locally rebuild the Lean repositories; our audit checks the theorem interfaces and their mathematical specialization in Log 50.

2. **Exact arithmetic chain and non-circularity check.**
   The three modules cited in Log 50 correspond to the verified reduction spine in `lsernau/grh-lean`:
   - `MainInequality.lean`: compares upper and lower bounds on lattice covolumes whose ratio factors into a product of $p$-adic indices, controlling prime counts without any zero-location assumption.
   - `OneSidedBound.lean`: deduces the one-sided twisted prime remainder bound $R_d(x) \le x^{-1/2 + \varepsilon}$ (for all large $x$, each $\varepsilon > 0$, and each prime $d \equiv d_0 \pmod{q_0}$).
   - `Zeros/Criterion.lean` (`New.LFunction_ne_zero_of_primeRemainder_le`): proves a Landau-type zero-free criterion (assuming $8 \mid q_0$, $d_0 \equiv 7 \pmod 8$, $\gcd(d_0, q_0) = 1$) converting $R_d(x) \le x^{\beta - 1}$ ($\beta > \frac12$) into $L(\rho, \psi) \neq 0$ for every Dirichlet character $\psi \pmod{q_0}$ and every $\rho \neq 1$ with $\operatorname{Re}\rho > \beta$.

   **Check of Log 50's specialization ($q_0 = 18480$, $d_0 = 9239$):**
   - $18480 = 2^4 \cdot 3 \cdot 5 \cdot 7 \cdot 11$, so $8 \mid q_0$;
   - $9239 \equiv 7 \pmod 8$;
   - $\gcd(9239, 18480) = 1$ (verified directly in [verify_theta_rkhs_operator.py](../scripts/verify_theta_rkhs_operator.py));
   - For the principal character $\psi_0 \pmod{18480}$, $L(s, \psi_0) = \zeta(s)\prod_{p \mid 18480}(1 - p^{-s})$, and every Euler factor $1 - p^{-s}$ is nonvanishing for $\operatorname{Re} s > 0$. Thus $L(\rho, \psi_0) \neq 0$ for all $\operatorname{Re}\rho > \beta$ ($\forall \beta > \frac12$) excludes every zeta zero with $\operatorname{Re}\rho > \frac12$; functional-equation symmetry $\xi(s) = \xi(1 - s)$ excludes $\operatorname{Re}\rho < \frac12$. No circular zero-free hypothesis is imported.

---

## 2. Audit of Logs 50, 51, and 52

### 2.1 Audit of Log 50 ([50_log49_audit_and_global_weil_generator.md](50_log49_audit_and_global_weil_generator.md))

- **Refinements to Log 49 (accepted):**
  1. Log 50's exact residual $E(v) = E(0) + 4v\int_0^b \sinh(2vy)\,\nu((y, b])\,dy$ cleanly sharpens [Log 49, §3.4](49_dilation_orbit_energy_and_green_obstruction.md): $M$ and $Q_0$ jointly cancel the boundary term $2\cosh(2bv)M(b)$ (dropping $Q_0$ leaves $\sim e^v/v$ even on RH).
  2. Log 50's tail repair for [Log 49, Theorem 24](49_dilation_orbit_energy_and_green_obstruction.md) at the subpower scale $q = \exp((\log x)^{2/3})$—using Log 43's actual Poisson bound $|\mathcal{J}_D(y)| \ll D\exp(-c\log^2(y/D))$ for $y/D \ge 2$ rather than a fixed-power bound $D(y/D)^{-B}$—makes the $O_B(x^{-B})$ Mellin truncation fully rigorous while leaving Theorem 24's lower bounds intact.
- **Spectral construction audit (verified):**
  - On $\mathcal{D}_0 = D_0 C_c^\infty(\mathbb{R};\mathbb{C})$, $Q(f, h) = \sum_{\gamma \in \Gamma} m_\gamma \widehat{f}(\gamma)\overline{\widehat{h}(\gamma)} \ge 0$, so $J_W f := (\widehat{f}(\gamma))_{\gamma \in \Gamma}$ is an isometry $\mathcal{D}_0 / \ker Q \to \ell^2(\Gamma, m)$.
  - Density in graph norm of $(D_{\mathrm{spec}}, \operatorname{Dom} D_{\mathrm{spec}})$ via $f_{L, \gamma_0}$ is rigorous: because $\Gamma$ is discrete ($\delta_0 := \min_{\gamma \in \Gamma\setminus\{\gamma_0\}} |\gamma - \gamma_0| > 0$), for $L \ge 1$ we have $|\widehat{h}(L(\gamma - \gamma_0))| \le C_5(1 + |\gamma - \gamma_0|)^{-5}$, which provides an $L$-uniform dominating majorant for $m_\gamma(1 + \gamma^2)^3|\widehat{h}(L(\gamma - \gamma_0))|^2$ against $N(T) = O(T\log(2+T))$.
  - **Multiplicity note:** Because $Q(f, h)$ evaluates only the scalar value $\widehat{f}(\gamma)$ (not higher derivatives $\widehat{f}^{(r)}(\gamma)$), any completion of $(\mathcal{D}_0, Q)$ has geometric multiplicity $1$ at every distinct ordinate $\gamma \in \Gamma$ (with spectral measure mass $m_\gamma$). Matching geometric multiplicity to $m_\gamma$ requires either simplicity of zeros ($m_\gamma = 1$, still open) or taking the direct-sum enlargement $\bigoplus_{\gamma \in \Gamma}\mathbb{C}^{m_\gamma}$.

### 2.2 Audit of Log 51 ([51_prime_side_theta_schur_complement.md](51_prime_side_theta_schur_complement.md))

All four sections of Log 51 were checked algebraically and hold unconditionally as stated:
1. **§1 (Prime-side Weil distribution $W = A + \check{A}$ and direct Fourier-sampling isometry on $V$):** Verified directly from the digamma integral $\int_0^\infty \frac{e^{-2l} - e^{-zl}}{1 - e^{-2l}}\,dl = \frac12(\psi(z/2) + \gamma_{\mathrm{E}})$, giving $A(e^{-yl}) = M'(y)/M(y)$ for $y > \frac12$, hence $A_l k(u + l) = uk(u)$, $W * k = 0$, and $Q(F_u, F_v) = L(u, \bar{v})$. Notice that $\mathcal{D}_0 \cap V$ is a closed codimension-2 subspace of $V = \{f : \|e^{Bs}f\|_{H^1(0,\infty)} < \infty\}$ ($B > \frac12$) because of the continuous pole-moment constraints, so one cannot extend $J_W$ from $\mathcal{D}_0$ to $V$ by density. Instead, we establish $J_W : V \to \ell^2(\Gamma, m)$ directly on all of $V$ in two steps:
   - *(Direct Fourier-sampling bound on $V$.)* For any $f \in V$ and any $\gamma \in \Gamma$ (note $0 \notin \Gamma$), integrating $\widehat{f}(\gamma) = \int_0^\infty f(s)e^{-i\gamma s}\,ds$ by parts once gives $\widehat{f}(\gamma) = \frac{1}{i\gamma}\bigl(f(0^+) + \int_0^\infty f'(s)e^{-i\gamma s}\,ds\bigr)$. By the 1D Sobolev embedding $H^1(0, \infty) \hookrightarrow L^\infty(0, \infty)$ and Cauchy–Schwarz against $e^{-Bs} \in L^2(0, \infty)$ ($B > 0$), both $|f(0^+)|$ and $\|f'\|_{L^1(0,\infty)}$ are bounded by $C_B \|f\|_V$. Hence $|\widehat{f}(\gamma)| \le C_B'(1 + |\gamma|)^{-1}\|f\|_V$. Since $N(T) = O(T\log(2 + T))$ gives $\sum_{\gamma \in \Gamma} m_\gamma (1 + |\gamma|)^{-2} < \infty$, the map $J_W f := (\widehat{f}(\gamma))_{\gamma \in \Gamma}$ is **directly bounded** from $V$ into $\ell^2(\Gamma, m)$: $\|J_W f\|_{\ell^2(\Gamma, m)} \ll_B \|f\|_V$.
   - *(Direct equality of sesquilinear forms on $V \times V$.)* On the theta family $\{F_u : u \in \mathbb{R}\} \subset V$, [Log 45](45_coupled_theta_form.md) and [Log 50](50_log49_audit_and_global_weil_generator.md) establish $Q(F_u, F_v) = L(u, v) = \sum_{\gamma \in \Gamma} m_\gamma \widehat{F_u}(\gamma)\overline{\widehat{F_v}(\gamma)} = \langle J_W F_u, J_W F_v \rangle_{\ell^2(\Gamma, m)}$ (using $\widehat{F_u}(\gamma) = \overline{b_u(\gamma)}$ and symmetry $\Gamma = -\Gamma$). Because both $Q(\cdot, \cdot)$ ([Log 51, §1](51_prime_side_theta_schur_complement.md)) and $\langle J_W \cdot, J_W \cdot \rangle_{\ell^2(\Gamma, m)}$ (just proved) are continuous sesquilinear forms on $V \times V$, and $\operatorname{span}\{F_u : u \in \mathbb{R}\}$ is **dense in $V$** ([Log 51, §1](51_prime_side_theta_schur_complement.md)), the two forms coincide identically on all of $V \times V$:
   $$Q(f, g) = \langle J_W f, J_W g \rangle_{\ell^2(\Gamma, m)} = \sum_{\gamma \in \Gamma} m_\gamma \widehat{f}(\gamma)\overline{\widehat{g}(\gamma)} \qquad (\forall f, g \in V). \tag{1}$$
   In particular, translating any compact $g \in \mathcal{D}_0$ into $(0, \infty)$ shows $J_W$ on $V$ is compatible with $J_W$ on $\mathcal{D}_0$ and maps $V / \ker Q$ isometrically onto a dense subspace of $\ell^2(\Gamma, m)$.
2. **§§2–3 (Boundary integral $L(it, -iv) = H(t, v) + B(t, v)$ and Schur bounds):** Both contour identities (3)–(4) verified to exact sign and factor $\frac12$. The even lower bound $S_{G_R^+} \ge -C_b R^{-2}e^{-\frac92 R - c e^R}I$, odd rank-one structure $S_{G_R^-} = S_{H_R^-} - q_R \otimes q_R + O_b(R^{-2}e^{-\frac{13}{2} R})$, and non-absorption obstruction $H_R^- \not\succeq c_0 D_R$ are solid.
3. **§4 (Prime-side jump operator $J_{\mathrm{jump}}$):** Renamed $J_{\mathrm{jump}}$ here to avoid clashing with Log 50's isometry $J_W$. The ground-state identity $Q(kp, kp) = \mathcal{E}_j(p) - \|p\|_{L^2(\pi_k)}^2$ on $\mathcal{K} = L^2(\pi_k) \ominus \operatorname{span}\{1, \tanh(s/2)\}$, the exterior PNT rate (11), local logarithmic compactness, and Threshold Theorem ($\inf\sigma_{\mathrm{ess}}(J_{\mathrm{jump}}) = 1$, $J_{\mathrm{jump}} p_h = p_h$ for $|h| < \frac12\log 2$) are all sound.

### 2.3 Audit of Log 52 ([52_even_schur_absorption_and_subthreshold_modes.md](52_even_schur_absorption_and_subthreshold_modes.md))

- **§1 (Fixed-$R$ synthesis theorem):** The cusp asymptotic $h(-a + y) \sim -\frac{\nu^2}{\sqrt{2}} y^{-9/2} e^{-\nu/y}$ ($\nu = \pi/8$) and iterated backward-difference construction $z_n \in T_G Y$ with $D[z_n] = 1$, $H[z_n] + |G[z_n]| \le (C_R^n / n!)^2$ rigorously show sharpness of the absorption ratio $-E[z_n]/(H[z_n] + D[z_n]) \to 1$ from below, and the $(0, 0)/(0, v)$ minor rules out $D + E \succeq 0$ prior to Schur elimination.
- **§2 (Quantitative synthesis):** The two-constants harmonic-measure bound $\|f\|_2 \le \exp(C\log(C/\epsilon)e^R)$ matches the exponential scale $e^R$ of Log 51's error $e^{-c e^R}$, with an open constant gap $2\gamma < c$.
- **§§3–4 (Subthreshold eigenfunctions of $J_{\mathrm{jump}}$):** The weak system $W * f = -\tau u$, $k * u = 0$, the non-temperedness of $u$, and the two-sided exponential oscillation $\limsup e^{-\beta t} B_0(t) = +\infty$, $\liminf e^{-\beta t} B_0(t) = -\infty$ for a mollified negative-energy test $g = f * \eta$ are rigorous and completely unconditional.

---

## 3. Establishing the Unified Global Self-Adjoint Operator

Combining Log 50's globally positive Weil pairing $Q \ge 0$ with the prime-side and theta-kernel frameworks of Logs 51–52 closes all open spectral signs in Logs 51–52 and establishes the global self-adjoint dilation generator $D$ in three unitarily equivalent realizations—including a **purely theta-kernel essential core** built without referencing $\zeta$ or its zeros.

### 3.1 Exact differential identity and Dirichlet core on the theta-kernel RKHS $\mathcal{H}_L$

Let $\mathcal{H}_L$ be the reproducing-kernel Hilbert space generated by the positive semidefinite kernel $L(u, v) = Q(F_u, F_v)$ on $\mathbb{R} \times \mathbb{R}$, realized concretely as the closure of $\operatorname{span}\{F_u : u \in \mathbb{R}\}$ in the Weil completion $\mathcal{H}_W = \overline{(V, Q) / \ker Q}$. Define the smooth Dirichlet coefficient space and theta-kernel core
$$\mathcal{C}_0 := \left\{\phi \in C_c^\infty(\mathbb{R};\mathbb{C}) : \int_{\mathbb{R}} \phi(u)\,k(u)\,du = 0\right\}, \qquad \mathcal{H}_L^0 := \bigl\{F[\phi] : \phi \in \mathcal{C}_0\bigr\}, \tag{2}$$
where $F[\phi](s) := \int_{\mathbb{R}} \phi(u) F_u(s)\,du = \mathbf{1}_{s \ge 0}\int_{\mathbb{R}} \phi(u) k(s + u)\,du \in V$.

**Lemma 1 (Exact kernel derivative and symmetry on $\mathcal{H}_L^0$).**
1. For all $u, v \in \mathbb{R}$,
   $$(\partial_u + \partial_v) L(u, v) = -(u + v)\,k(u)\,k(v). \tag{3}$$
2. For every $\phi \in \mathcal{C}_0$, $F[\phi](0^+) = \int_{\mathbb{R}} \phi(u)k(u)\,du = 0$, so $-i\partial_s F[\phi] = F[i\phi'] \in V$ with no boundary delta at $s = 0$, and $J_W(F[i\phi'])(\gamma) = \gamma\,J_W(F[\phi])(\gamma)$ for all $\gamma \in \Gamma$.
3. The operator $D_L^0 : F[\phi] \mapsto F[i\phi']$ is well-defined and symmetric on $\mathcal{H}_L^0 \subset \mathcal{H}_L$, with quadratic form
   $$\langle D_L^0 F[\phi_1], F[\phi_2] \rangle_{\mathcal{H}_L} = i\iint_{\mathbb{R}^2} \phi_1'(u)\overline{\phi_2(v)}\,L(u, v)\,du\,dv. \tag{4}$$

*Proof.*
1. From $L(u, v) = \int_0^\infty (2s - u - v)k(u - s)k(v - s)\,ds$ ([Log 45](45_coupled_theta_form.md)), shifting $s' = s - h$ gives $L(u + h, v + h) = \int_{-h}^\infty (2s' - u - v)k(u - s')k(v - s')\,ds'$. Differentiating at $h = 0$ by Leibniz's rule yields $(\partial_u + \partial_v) L(u, v) = -(u + v)k(u)k(v)$.
2. Directly from $\widehat{F_u}(\gamma) = e^{i\gamma u}\int_u^\infty k(t)e^{-i\gamma t}\,dt$, we have $\partial_u \widehat{F_u}(\gamma) = i\gamma\widehat{F_u}(\gamma) - k(u)$. Integrating by parts against $\phi \in \mathcal{C}_0$ gives
   $$J_W(F[i\phi'])(\gamma) = \int_{\mathbb{R}} i\phi'(u)\widehat{F_u}(\gamma)\,du = -i\int_{\mathbb{R}} \phi(u)\bigl(i\gamma\widehat{F_u}(\gamma) - k(u)\bigr)\,du = \gamma\,J_W(F[\phi])(\gamma).$$
3. If $F[\phi] = 0$ in $\mathcal{H}_L$, then $J_W(F[\phi]) = 0$, hence $J_W(F[i\phi']) = \gamma J_W(F[\phi]) = 0$, so $F[i\phi'] = 0$ in $\mathcal{H}_L$; thus $D_L^0$ is well-defined. Symmetry follows directly from (3) and integration by parts:
   $$\langle D_L^0 F[\phi_1], F[\phi_2] \rangle - \langle F[\phi_1], D_L^0 F[\phi_2] \rangle = -i\iint \phi_1(u)\overline{\phi_2(v)}\,(\partial_u + \partial_v)L(u, v)\,du\,dv = i\iint \phi_1(u)\overline{\phi_2(v)}(u + v)k(u)k(v)\,du\,dv = 0$$
   because $\int \phi_1 k = \int \phi_2 k = 0$. $\square$

**Lemma 2 (Essential self-adjointness on the theta-kernel core $\mathcal{H}_L^0$).**
The symmetric operator $D_L^0$ on $\mathcal{H}_L^0$ is **essentially self-adjoint** in $\mathcal{H}_L$, and its unique self-adjoint closure $D_L := \overline{D_L^0}$ satisfies $J_W D_L J_W^{-1} = D_{\mathrm{spec}}$.

*Proof.* By Lemma 1(2), $J_W D_L^0 J_W^{-1} \subseteq D_{\mathrm{spec}}$. It suffices to show that $\operatorname{ran}(D_L^0 \mp i)$ is dense in $\mathcal{H}_L$, i.e. that any $a \in \ell^2(\Gamma, m)$ orthogonal to $J_W\bigl((D_L^0 \mp i)\mathcal{H}_L^0\bigr)$ vanishes.

Fix $y = 1$ (either sign $\pm iy$ is identical; we treat both explicitly). Define the continuous function $h_a(t) := \langle J_W(F_t), a \rangle_{\ell^2(\Gamma, m)}$. Since $L(t, t) = 2\int_{|t|}^\infty s\,k(s)^2\,ds$ and $k(s) \sim 4\pi^2 e^{9|s|/2}e^{-\pi e^{2|s|}}$, Cauchy–Schwarz yields the double-exponential decay
$$|h_a(t)| \le \sqrt{L(t, t)}\,\|a\|_{\ell^2(\Gamma, m)} \ll_a \exp\!\left(-c e^{2|t|}\right) \qquad (|t| \to \infty,\;\forall c < \pi). \tag{5}$$

- **Case $(D_L^0 - i)$:** Given $\eta \in C_c^\infty(\mathbb{R})$, define $\phi(u) := -i e^u\int_{-\infty}^u e^{-t}\eta(t)\,dt$. Then $(i\partial_u - i)\phi = \eta$, and $\phi \in \mathcal{C}_0$ iff $\eta$ satisfies the two linear conditions
  $$\int_{\mathbb{R}} \eta(t)\,e^{-t}\,dt = 0 \qquad \text{and} \qquad \int_{\mathbb{R}} \eta(t)\,K_+(t)\,dt = 0, \qquad K_+(t) := e^{-t}\int_t^\infty e^u k(u)\,du.$$
  If $a \perp J_W\bigl((D_L^0 - i)\mathcal{H}_L^0\bigr)$, then $\int_{\mathbb{R}} \eta(t) h_a(t)\,dt = 0$ for all such $\eta$, so $h_a(t) = c_1 e^{-t} + c_2 K_+(t)$ for all $t \in \mathbb{R}$. As $t \to -\infty$, $K_+(t) = M(1)e^{-t} + O(e^{-t - c e^{2|t|}})$ with $M(1) = \xi(\frac32) > 0$; since $h_a(t) \to 0$, we must have $c_1 + c_2 M(1) = 0$, leaving $h_a(t) = -c_2 e^{-t}\int_{-\infty}^t e^u k(u)\,du$. As $t \to +\infty$, this decays like $-c_2 M(1)e^{-t}$, contradicting (5) unless $c_2 = 0$. Hence $c_1 = c_2 = 0$ and $h_a \equiv 0$.
- **Case $(D_L^0 + i)$:** Take $\phi(u) := -i e^{-u}\int_{-\infty}^u e^t\eta(t)\,dt$. Then $(i\partial_u + i)\phi = \eta$, and $\phi \in \mathcal{C}_0$ iff $\int \eta(t)e^t\,dt = \int \eta(t)K_-(t)\,dt = 0$ where $K_-(t) := e^t\int_t^\infty e^{-u}k(u)\,du$. Orthogonality yields $h_a(t) = c_1 e^t + c_2 K_-(t)$. As $t \to +\infty$, $K_-(t) = O(e^{-c e^{2t}})$ while $e^t \to +\infty$, forcing $c_1 = 0$ by (5). As $t \to -\infty$, $K_-(t) \sim M(-1)e^t = M(1)e^t$, contradicting (5) unless $c_2 = 0$. Hence $h_a \equiv 0$.

Because $\operatorname{span}\{F_t : t \in \mathbb{R}\}$ is dense in $\mathcal{H}_L$ ([Log 51, §1](51_prime_side_theta_schur_complement.md)), $h_a \equiv 0$ implies $a = 0$. Therefore $\operatorname{def}(D_L^0) = (0, 0)$, so $D_L^0$ is essentially self-adjoint and $J_W \overline{D_L^0} J_W^{-1} = D_{\mathrm{spec}}$. $\square$

### 3.2 Main Theorem: Unified Global Self-Adjoint Weil Dilation Operator

**Theorem 25 (Unified Global Self-Adjoint Weil Dilation Operator).**
Assuming the externally verified one-sided prime remainder theorem of Alpöge / `lsernau/grh-lean` ([Log 50, eq. (2)](50_log49_audit_and_global_weil_generator.md)):

1. **Global Weil positivity and closure of Logs 51–52 signs.** The exact prime-side Weil form $Q(f, g) = W(f * \widetilde{g})$ is globally positive semidefinite on $\mathcal{D}_0$ and $V$. In particular:
   - Both cusp Schur complements of [Logs 51–52](51_prime_side_theta_schur_complement.md) are globally positive semidefinite: $S_{G_R^+} \succeq 0$ and $S_{G_R^-} \succeq 0$ for every sufficiently large $R$, and the even absorption constant of [Log 52, §1](52_even_schur_absorption_and_subthreshold_modes.md) equals $1$.
   - The explicit prime-side self-adjoint jump operator $J_{\mathrm{jump}}$ of [Log 51, §4](51_prime_side_theta_schur_complement.md) on $\mathcal{K} = L^2(\pi_k) \ominus \operatorname{span}\{1, \tanh(s/2)\}$ satisfies
     $$J_{\mathrm{jump}} \ge I, \qquad \sigma(J_{\mathrm{jump}}) \subseteq [1, \infty), \qquad \min\sigma(J_{\mathrm{jump}}) = \inf\sigma_{\mathrm{ess}}(J_{\mathrm{jump}}) = 1,$$
     excluding all subthreshold eigenvalues in $(0, 1)$ ([Log 52, §§3–4](52_even_schur_absorption_and_subthreshold_modes.md)).
2. **Three canonically unitarily equivalent global realizations.** Let $\mathcal{H}_W := \overline{\mathcal{D}_0 / \ker Q}^{\|\cdot\|_Q}$, $\mathcal{H}_{\mathrm{spec}} := \ell^2(\Gamma, m)$, $\mathcal{H}_J := \overline{\operatorname{ran}(J_{\mathrm{jump}} - I)^{1/2}} = \ker(J_{\mathrm{jump}} - I)^\perp \subseteq \mathcal{K}$, and $\mathcal{H}_L := \overline{\operatorname{span}\{F_u\}}^{\|\cdot\|_L}$. The maps
   - $J_W : \mathcal{H}_W \xrightarrow{\sim} \mathcal{H}_{\mathrm{spec}}$, $J_W([f]) = (\widehat{f}(\gamma))_{\gamma \in \Gamma}$,
   - $\Psi_J : \mathcal{H}_W \xrightarrow{\sim} \mathcal{H}_J$, $\Psi_J([kp]) = (J_{\mathrm{jump}} - I)^{1/2} p$ ($kp \in \mathcal{D}_0$),
   - $\iota_L : \mathcal{H}_L \xrightarrow{\sim} \mathcal{H}_W$ (inclusion of the dense half-line span $\{F_u\} \subset V$)

   are surjective unitary isomorphisms.
3. **Global self-adjoint dilation generator $D$ and its spectrum.** Translation $(T_v f)(u) = f(u - v)$ induces a strongly continuous unitary group $U_v = e^{-ivD}$ on $\mathcal{H}_W$, whose self-adjoint Stone generator $D = D^*$ is unitarily equivalent to:
   - $D_{\mathrm{spec}}$ on $\ell^2(\Gamma, m)$: $(D_{\mathrm{spec}} a)_\gamma = \gamma a_\gamma$ with core $J_W(\mathcal{D}_0)$;
   - $D_J := \Psi_J D \Psi_J^{-1}$ on $\mathcal{H}_J$: closure of $T p \mapsto T(-ip' - i(\log k)'p)$ on $T(\mathcal{C}_J)$ where $T = (J_{\mathrm{jump}} - I)^{1/2}$ and $\mathcal{C}_J = \{f/k : f \in \mathcal{D}_0\}$;
   - $D_L := \iota_L^{-1} D \iota_L$ on $\mathcal{H}_L$: unique self-adjoint closure of $D_L^0(F[\phi]) = F[i\phi']$ on the Dirichlet theta-kernel core $\mathcal{H}_L^0$.

   Its spectrum is purely discrete,
   $$\sigma(D) = \sigma_p(D) = \Gamma = \bigl\{\gamma \in \mathbb{R} : \xi(\tfrac12 + i\gamma) = 0\bigr\},$$
   with spectral measure mass $m_\gamma$ and geometric multiplicity $1$ at each distinct ordinate $\gamma \in \Gamma$.

*Proof.* Part 1 follows from Log 50's global positivity $Q \ge 0$ on $\mathcal{D}_0$, continuity of $Q$ on $V$ (giving $L \succeq 0$ and $S_{G_R^\pm} \succeq 0$), and the form-core density of $\mathcal{C}_J$ for $\mathcal{E}_j$ ([Log 51, §4](51_prime_side_theta_schur_complement.md)), which extends $\mathcal{E}_j(p) \ge \|p\|_{L^2(\pi_k)}^2$ to all of $\operatorname{Dom}(J_{\mathrm{jump}}^{1/2})$ and hence yields $J_{\mathrm{jump}} \ge I$. For Part 2, $J_W$ and $\iota_L$ are established in Log 50 and Log 51 §1; for $\Psi_J$, $\|Tp\|_{L^2(\pi_k)}^2 = \mathcal{E}_j(p) - \|p\|_{L^2(\pi_k)}^2 = Q(kp, kp)$ on $\mathcal{C}_J$, and because $\mathcal{C}_J$ is a form core for $\mathcal{E}_j$, for any $q \in \operatorname{Dom}(T)$ there exist $p_n \in \mathcal{C}_J$ with $\|T(p_n - q)\|_{L^2(\pi_k)}^2 \le \mathcal{E}_j(p_n - q) \to 0$, so $T(\mathcal{C}_J)$ is dense in $\overline{\operatorname{ran}(T)} = \mathcal{H}_J$. Part 3 follows from Log 50 (for $D_{\mathrm{spec}}$), unitary conjugation by $\Psi_J$ (for $D_J$), and Lemma 2 (for $D_L$). $\square$

---

## 4. Direct Numerical Verification of the Theta-Kernel Operator $D_L$

To verify Theorem 25 independently of both $\zeta(s)$ and prime sums, [verify_theta_rkhs_operator.py](../scripts/verify_theta_rkhs_operator.py) evaluates $k(u)$ and $L(u, v)$ directly from the Jacobi theta series on a 220-node Gauss–Legendre grid on $[-1.6, 1.6]$, constructs an oscillatory basis of $\mathcal{C}_0$ ($\cos(\omega_j u), \sin(\omega_j u)$ windowed by $e^{-1.2 u^2}$ and projected orthogonal to $k(u)$ to $\le 9.4 \times 10^{-17}$), assembles the Gram matrix $G_{ij} = \langle F[\phi_i], F[\phi_j] \rangle_{\mathcal{H}_L}$ and generator matrix $A_{ij} = i\iint \phi_i'(u)\phi_j(v) L(u, v)\,du\,dv$, and solves the Hermitian generalized eigenvalue problem $A c = \lambda G c$ on the well-conditioned subspace of $G$ ($\lambda_G > 10^{-13}\lambda_{G,\max}$, dimension $13$):

- **Identity (3) check:** $(\partial_u + \partial_v)L(u, v) = -(u + v)k(u)k(v)$ matches to relative error $\le 1.0 \times 10^{-10}$ across tested points.
- **Positivity & Hermiticity:** Grid minimum eigenvalue of $L(u, v)$ is $-3.2 \times 10^{-18}$ (machine zero); Hermiticity error $\|A - A^*\|/\|A\| = 6.43 \times 10^{-14}$.
- **Eigenvalues of $D_L$ built purely from $k(u)$ vs. Riemann zeta zeros:**

| Mode | Generalized eigenvalue $\lambda_\theta$ of $D_L$ | True ordinate $\gamma_n$ | Relative error |
|---:|---:|---:|---:|
| $1$ | $14.134725$ | $14.134725$ | $2.56 \times 10^{-11}$ |
| $2$ | $21.022040$ | $21.022040$ | $1.29 \times 10^{-8}$ |
| $3$ | $25.011013$ | $25.010858$ | $6.23 \times 10^{-6}$ |
| $4$ | $30.764760$ | $30.424876$ | $1.12 \times 10^{-2}$ |

The rapid accuracy falloff past mode $3$ reflects float64 conditioning of the exponentially decaying real-variable theta kernel $L(u, v)$ on this 13-dimensional subspace. This finite discretization demonstrates computational usability of the theta-kernel generator $D_L^0$ on low modes without inputting zeta zeros or prime sums; it does not certify global positivity or recover higher modes beyond what is reported above.

---

## 5. Status Summary

- **Established:** The global self-adjoint Weil dilation operator $D = D^*$ with purely discrete spectrum $\sigma(D) = \Gamma$ is rigorously constructed and unitarily identified across $\ell^2(\Gamma, m)$ (Log 50), the prime-side jump-form space $\ker(J_{\mathrm{jump}} - I)^\perp$ (Log 51 §4), and the classical theta-kernel RKHS $\mathcal{H}_L$ with its explicit essential core $\mathcal{H}_L^0$ (Theorem 25), using the externally machine-verified Alpöge–Sernau–Sutherland theorem for global positivity $Q \ge 0$.
- **Remaining independent questions (outside establishing $D$):**
  1. Finding an *internal* proof of $S_{G_R^+} \succeq 0$ or $J_{\mathrm{jump}} \ge I$ directly from the prime-side theta/Schur/jump estimates of Logs 51–52 without importing the external lattice-covolume theorem;
  2. Simplicity of zeros ($m_\gamma = 1$), which determines whether the canonical scalar Weil completion automatically matches geometric multiplicity to analytic multiplicity.
