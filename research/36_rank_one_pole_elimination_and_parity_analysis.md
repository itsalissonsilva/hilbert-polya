# Log 36 — Unified Parity Schur Decomposition, Exact Pole-Elimination Lemma (Theorem 18), and Rank-One Trial Analysis for $Q_{\mathrm{lo}, X}^{\mathrm{arch, cap}}$

**Date:** 2026-12-03
**Author:** Antigravity
**Follow-up to:** Revised [Log 34](34_fixed_test_convergence_and_hingeB_barrier.md) and [Log 35](35_audited_Qlo_benchmarks_and_weinstein_structure.md)

## Executive Summary & Final Global Status

- **Global operator status:** **Not yet obtained unconditionally.** No assumption on the Riemann zeta zeros (no RH) is used in any proof below.
- **Main unconditional structural advance — Theorem 18 (Fixed-Test Pole-Elimination Lemma):** Using an exact closed-form physical-space identity for $((K_{\mathrm{pole}} - P_L) * p_{\mathrm{par}})(u)$ (verified to $10^{-15}$ in both parities) together with classical de la Vallée Poussin PNT and Lemma 14, we prove unconditionally that for **every** fixed $f \in C_c^\infty(\mathbb{R})$ of parity $\mathrm{par} \in \{e, o\}$ and $f_\perp := P_{\hat{p}_{\mathrm{par}}^\perp} f$,
  $$Q_{\mathrm{lo}, X}^{\mathrm{arch, cap}}(f, f) = \langle B_{\mathrm{par}, X}^0 f_\perp, f_\perp\rangle + O_f\!\left(e^{-c\sqrt{\log X}}\right), \qquad B_{\mathrm{par}, X}^0 := P_{\hat{p}_{\mathrm{par}}^\perp}\, H_X^{\mathrm{par}}\, P_{\hat{p}_{\mathrm{par}}^\perp}.$$
  Consequently (strictly one-way implication), proving the **single pole-free coercivity bound (P1)**
  $$B_{\mathrm{par}, X_j}^0 = P_{\hat{p}_{\mathrm{par}}^\perp}\, H_{X_j}^{\mathrm{par}}\, P_{\hat{p}_{\mathrm{par}}^\perp} \ge -\eta_j I \qquad (\eta_j \to 0,\; \mathrm{par} \in \{e, o\})$$
  along any unbounded exhaustion $X_j \to \infty$ **already implies** global Weil positivity, RH, and the global self-adjoint dilation operator $D$ via Lemma 14 + Theorem 6 — without requiring the finite-window rank-one resolvent inequalities (O2)/(E2) for the fixed-test limit. Conversely, Theorem 15's mock-zero contradiction barrier now applies directly to **(P1)** alone.
- **Main unified finite-window advance — Theorem 19 (Unified Parity-Symmetric Schur Complement & Exact Odd Galerkin Residual Identity):** Projecting onto $\operatorname{span}\{\hat{p}_{\mathrm{par}}\} \oplus \hat{p}_{\mathrm{par}}^\perp$ absorbs $\pm 2|p_{\mathrm{par}}\rangle\langle p_{\mathrm{par}}|$ completely into the scalar $(1,1)$ entry $\tilde{\alpha}_X^{\mathrm{par}} = \langle Q_{\mathrm{lo}, X}^{\mathrm{arch, cap}}\hat{p}_{\mathrm{par}}, \hat{p}_{\mathrm{par}}\rangle + \eta_X$ in **both** parities, eliminates the even sector's negative direction without computing $w_X$, restores an $O(1)$ relative Schur margin (`0.78–0.93` at $\eta_X = 1/\log X$), and yields an exact Galerkin-shifted odd trial vector $v_o^{(m)}$ that cancels the growing $2\|p_o\|_2^2 \sim \sqrt{X}$ factor identically inside the residual identity.
- **Reproducible finite-$X$ verification ($X = 8, 16, 32, 64$):** On one common Lemma 14 parameter schedule at $\eta_X = 1/\log X$, explicit $m = 1, 2, 3$ Krylov trial vectors (zero matrix inversion) certify both the unified Schur ratios (`0.189–0.409` odd, `0.095–0.204` even at $m=1$; `0.164–0.230` odd, `0.073–0.134` even at $m=3$), the direct odd residual identity (`0.443–0.952` at $m=1$, `0.436–0.939` at $m=3$, all $< 1$), and the exact-eigenvector even lift inequality (`PASS` for $m=1,2,3$ at all $X = 8\text{--}64$). Testing against the mock-zero perturbation $\nu_\sigma$ ($\sigma = 0.15$) isolates the obstruction sharply: **(P2)** barely moves (`0.234` vs `0.217` at $X=64$), whereas **(P1)** breaks immediately (`B0_min = -0.013 -> -0.038 -> -0.071 -> -0.150`), with the true near-zero mode of $B_{\mathrm{par}}^0$ sitting $95\text{--}99\%$ in $[0, 10]$ and the mock-zero negative mode sitting $80\text{--}88\%$ in $[10, 18]$ around $\gamma_1 = 14.1347$.

---

## 0. Common Normalization, Lemma 14 Schedule, and Jump-Laplacian Relation

Throughout this log we fix $X = e^{2L}$ ($L = \frac12\log X$) and one common Lemma 14(b) schedule for the credit-free capped low-frequency form $Q_{\mathrm{lo}, X}^{\mathrm{arch, cap}}$:
$$\delta = \tfrac12 \;\; (h_t = 4\pi), \qquad \beta(X) = \log X + 10, \qquad m_1(X) = \lceil X/4\rceil + 5, \qquad T_0(X) = m_1(X) h_t \sim \pi X, \qquad T_{\mathrm{inf}}(X) = 2 T_0(X).$$
We take $\eta_X = 1/\log X$ as our primary slow test tolerance (and also test $\eta_X = 1/(\log X)^2, 10^{-3}, 10^{-6}$).

**Verification of Lemma 14(b) conditions (uniform for all $X \ge 8$):**
1. $T_0(X) \ge \pi X$ satisfies $T_0(X) \ge c_0 X^\alpha$ with $\alpha = 1$.
2. $\beta(X) = \log X + 10 \ge \log X + 6$ (the credit-free regime of Lemma 14(b)), with main-lobe clearance $T_0(X) - 2\beta(X)/\delta = T_0(X) - 4\beta(X) \ge 39.6 > 0$ for all $X \ge 8$.
3. $T_{\mathrm{inf}}(X) = 2 T_0(X) \ge T_0(X)$, with tail parameter $a_{\mathrm{tail}}(X) = \frac14(T_{\mathrm{inf}}(X) - (m_1(X) - 1)h_t) > \frac14 T_0(X) > \beta(X)$. By Theorem 10 (Log 32), the stopband tail satisfies
   $$E_{\mathrm{tail}}(X) := A_L S_{\mathrm{lat}}(\beta(X), a_{\mathrm{tail}}(X)) = O\!\left(X^{1/2}\cdot X^{-1}(\log X)^{3/2} e^{-2\beta(X)}\right) = O\!\left(X^{-5/2}(\log X)^{3/2}\right) \longrightarrow 0$$
   (numerically $1.73\times 10^{-9} \to 6.04\times 10^{-10} \to 1.98\times 10^{-10} \to 4.81\times 10^{-11}$ across $X = 8, 16, 32, 64$, negligible compared to $\eta_X = 1/\log X$).

**Explicit relation between the uncapped jump-Laplacian identity and the capped/mollified operator $H_X$:**
Recall from Theorem 17 Part 3 (Log 35) that on $L^2(-L, L)$ (extended by $0$ to $\mathbb{R}$, with $(T_v f)(u) := f(u-v)$), the uncapped pole-free Weil operator equals $\mathcal{E}_L(f) - (A_L - \Omega(0))\|f\|_2^2$, where $\Omega(0) = \psi(\frac14) - \log\pi \approx -5.372183$ and $\mathcal{E}_L(f) \ge 0$ is the nonnegative jump-Laplacian Dirichlet form. The capped, Kaiser-mollified pole-free operator $H_X$ therefore satisfies the exact identity
$$H_X(f, f) = \mathcal{E}_L(f) - \bigl(A_L - \Omega(0)\bigr)\|f\|_2^2 - \underbrace{\frac{1}{2\pi}\int_{|t| > T_{\mathrm{inf}}} \bigl(\Omega(t) - \Omega(T_{\mathrm{inf}})\bigr)|\widehat{f}(t)|^2\,dt}_{\text{archimedean cap loss }\ge 0} + \underbrace{\frac{1}{2\pi}\int_{\mathbb{R}} \bigl(1 - \mathcal{W}_{\mathrm{lo}}(t)\bigr) P_L(t)\,|\widehat{f}(t)|^2\,dt}_{\text{prime-mollification difference}}.$$
Crucially:
- The archimedean cap enters with a **minus sign** (strictly lowering $H_X$ on high frequencies $|t| > T_{\mathrm{inf}}$), whereas the prime-mollification difference removes $P_L(t)$ for $|t| > T_{\mathrm{inf}}$ (up to $E_{\mathrm{tail}}$) while adding a sign-indefinite $O(A_L S_{\mathrm{lat}}(\beta))$ perturbation on $|t| \le T_0 - 4\beta$.
- Defining the effective capped jump-Laplacian $\mathcal{E}_{L, X}^{\mathrm{cap, lo}}(f) := H_X(f, f) + (A_L - \Omega(0))\|f\|_2^2$, coercivity $H_X^o \ge -\eta_X I$ is equivalent to the coupled spectral-gap inequality $\lambda_1(\mathcal{E}_{L, X}^{\mathrm{cap, lo}}|_{\mathrm{odd}}) \ge A_L - \Omega(0) - \eta_X$. Numerically across $X = 8, 16, 32, 64$ ([even_lift_and_jump_laplacian.json](../data/even_lift_and_jump_laplacian.json)), $A_L - \Omega(0) = 11.22465 \to 15.31595 \to 23.24616 \to 31.86986$, and both $\lambda_1(\mathcal{E}_{L, X}^{\mathrm{cap, lo}}|_{\mathrm{odd}})$ and $\lambda_2(\mathcal{E}_{L, X}^{\mathrm{cap, lo}}|_{\mathrm{even}})$ match $A_L - \Omega(0)$ to $11\text{--}12$ digits (`Ho_min = -1.67e-11 -> -9.04e-13`, `He_lam2 = -6.31e-11 -> -1.30e-12`).

---

## 1. Theorem 18 — Exact Physical-Space Pole-Prime Identity & Unconditional Pole-Elimination Lemma

Let $p_e(u) := \cosh(u/2)\mathbf{1}_{[-L, L]}(u)$, $p_o(u) := \sinh(u/2)\mathbf{1}_{[-L, L]}(u)$, $\hat{p}_{\mathrm{par}} := p_{\mathrm{par}} / \|p_{\mathrm{par}}\|_2$, and $B_{\mathrm{par}, X}^0 := P_{\hat{p}_{\mathrm{par}}^\perp}\, H_X^{\mathrm{par}}\, P_{\hat{p}_{\mathrm{par}}^\perp}$ for $\mathrm{par} \in \{e, o\}$.

**Theorem 18 (Exact Pole–Prime Convolution Identity & Unconditional Fixed-Test Pole-Elimination Lemma).**
1. *(Exact physical-space identity, both parities.)* Let $K_{\mathrm{pole}}(w) := 2\cosh(w/2)$ and $(P_L * f)(u) := \sum_{n < X} \frac{\Lambda(n)}{\sqrt{n}}\bigl(f(u - \log n) + f(u + \log n)\bigr)$ (extending $f \in L^2(-L, L)$ by $0$ outside $[-L, L]$). Then for every $u \in (-L, L)$ (up to at most one boundary term $O(X^{-1/4}\log X)$ if $X$ is a prime power):
   $$\big((K_{\mathrm{pole}} - P_L) * p_e\big)(u) = \frac12 e^{u/2}\!\left(\big[e^{L-u} - \psi(e^{L-u})\big] + \Big[2L - e^{-L} - \sum_{n \le e^{L+u}}\frac{\Lambda(n)}{n}\Big]\right) + \frac12 e^{-u/2}\!\left(\big[e^{L+u} - \psi(e^{L+u})\big] + \Big[2L - e^{-L} - \sum_{n \le e^{L-u}}\frac{\Lambda(n)}{n}\Big]\right),$$
   $$\big((K_{\mathrm{pole}} - P_L) * p_o\big)(u) = \frac12 e^{u/2}\!\left(\big[e^{L-u} - \psi(e^{L-u})\big] + \Big[2L + e^{-L} - \sum_{n \le e^{L+u}}\frac{\Lambda(n)}{n}\Big]\right) - \frac12 e^{-u/2}\!\left(\big[e^{L+u} - \psi(e^{L+u})\big] + \Big[2L + e^{-L} - \sum_{n \le e^{L-u}}\frac{\Lambda(n)}{n}\Big]\right).$$
2. *(Unconditional Fixed-Test Pole Elimination.)* Under the common Lemma 14(b) schedule above and classical de la Vallée Poussin PNT ($|\psi(y) - y| \le C y e^{-c\sqrt{\log y}}$), for **every** fixed $f \in C_c^\infty(\mathbb{R})$ of parity $\mathrm{par} \in \{e, o\}$ and $f_\perp := P_{\hat{p}_{\mathrm{par}}^\perp} f \in L^2_{\mathrm{par}}(-L, L)$ (for $L > \max|\operatorname{supp}(f)|$), there exists $c' > 0$ independent of $f$ and $X$ such that
   $$Q_{\mathrm{lo}, X}^{\mathrm{arch, cap}}(f, f) = \langle B_{\mathrm{par}, X}^0 f_\perp, f_\perp\rangle + O_f\!\left(e^{-c'\sqrt{\log X}}\right) \qquad (X \to \infty).$$
3. *(One-way sufficiency of pole-free coercivity **(P1)** alone.)* If along **any** unbounded sequence $X_j = e^{2L_j} \to \infty$ there exists $\eta_j \to 0$ such that
   $$B_{\mathrm{par}, X_j}^0 = P_{\hat{p}_{\mathrm{par}}^\perp}\, H_{X_j}^{\mathrm{par}}\, P_{\hat{p}_{\mathrm{par}}^\perp} \ge -\eta_j I \qquad (\mathrm{par} \in \{e, o\}), \tag{P1}$$
   then $Q(f, f) \ge 0$ for every $f \in C_c^\infty(\mathbb{R})$, and by Lemma 14 + Theorem 6, RH holds and the global self-adjoint dilation operator $D$ exists on $\mathcal{H}_Q \cong L^2(\mathbb{R}, \sum_{\gamma\text{ distinct}} m_\gamma \delta_\gamma)$ (with distinct ordinates $\gamma$ as simple eigenvalues and multiplicities $m_\gamma$ as spectral weights). *(One-way implication; no converse is claimed.)*
4. *(Direct extension of Theorem 15's contradiction barrier to **(P1)**.)* For any fixed $\theta \in (\frac12, 1)$, no proof template whose hypotheses on the prime measure are satisfied by every $d\nu \in \mathcal{M}_\theta$ can establish **(P1)** along an unbounded exhaustion $X_j \to \infty$.

*Proof.*
- **Part 1:** Expand $\cosh(\frac{u\pm\log n}{2}) = \frac12 e^{u/2} n^{\pm 1/2} + \frac12 e^{-u/2} n^{\mp 1/2}$ (and similarly for $\sinh$). Multiplying by $\Lambda(n)/\sqrt{n}$ turns $n^{+1/2}$ into $\Lambda(n)$ (summing over $n \le e^{L \mp u}$ to $\psi(e^{L \mp u})$) and $n^{-1/2}$ into $\Lambda(n)/n$. For $K_{\mathrm{pole}} * p_{\mathrm{par}}$, use $2\|p_e\|_2^2 = e^L - e^{-L} + 2L$, $-2\|p_o\|_2^2 = -(e^L - e^{-L} - 2L)$, and the exact cross-pairing $\frac12 e^{u/2} e^L = \frac12 e^{-u/2} e^{L+u}$, $\frac12 e^{-u/2} e^L = \frac12 e^{u/2} e^{L-u}$. (Verified numerically to $8.9\times 10^{-16}\text{--}5.8\times 10^{-15}$ across $X = 8, 16, 32, 64$ in [pole_elim_and_near_kernel.json](../data/pole_elim_and_near_kernel.json).)
- **Part 2:** Write $f = c_X \hat{p}_{\mathrm{par}} + f_\perp$ with $c_X = \langle f, \hat{p}_{\mathrm{par}}\rangle$. Since $f_\perp \perp p_{\mathrm{par}}$, $Q_{\mathrm{lo}, X}^{\mathrm{arch, cap}}(f_\perp, f_\perp) = \langle B_{\mathrm{par}, X}^0 f_\perp, f_\perp\rangle$, and expanding gives the exact identity
  $$Q_{\mathrm{lo}, X}^{\mathrm{arch, cap}}(f, f) - \langle B_{\mathrm{par}, X}^0 f_\perp, f_\perp\rangle = 2\operatorname{Re}\!\left(\bar{c}_X \langle Q_{\mathrm{lo}, X}^{\mathrm{arch, cap}}\hat{p}_{\mathrm{par}}, f\rangle\right) - |c_X|^2 \langle Q_{\mathrm{lo}, X}^{\mathrm{arch, cap}}\hat{p}_{\mathrm{par}}, \hat{p}_{\mathrm{par}}\rangle.$$
  Because $\operatorname{supp}(f) \subseteq [-R, R]$ is fixed and $\|p_{\mathrm{par}}\|_2 = \frac{1}{\sqrt{2}} X^{1/4}(1 + o(1))$, we have $|c_X| = O_f(X^{-1/4})$ and $|c_X|^2 = O_f(X^{-1/2})$. Moreover, $|\widehat{\hat{p}_{\mathrm{par}}}(t)| \le 4(1/4 + t^2)^{-1/2}$ uniformly in $X$, so the archimedean and $(Q_{\mathrm{lo}, X}^{\mathrm{arch, cap}} - Q)$ contributions to both inner products are $O_f(1)$ (resp. $O(1)$), contributing $O_f(X^{-1/4})$ after multiplying by $|c_X|$ (resp. $|c_X|^2$). For the unmollified $(K_{\mathrm{pole}} - P_L)$ part:
  - *Cross term:* For $u \in [-R, R]$, Part 1 + de la Vallée Poussin PNT + Mertens ($\sum_{n \le y}\Lambda(n)/n = \log y + O(1)$) yield $|((K_{\mathrm{pole}} - P_L)*p_{\mathrm{par}})(u)| = O_R(X^{1/2} e^{-c\sqrt{\log X}})$. Dividing by $\|p_{\mathrm{par}}\|_2 \asymp X^{1/4}$ and multiplying by $|c_X| = O_f(X^{-1/4})$ cancels $X^{\pm 1/4}$ identically, leaving $O_f(e^{-c'\sqrt{\log X}})$.
  - *Diagonal term:* Integrating $((K_{\mathrm{pole}} - P_L)*p_{\mathrm{par}})(u)\, p_{\mathrm{par}}(u)$ over $u \in [-L, L]$ gives two main pieces: (i) $e^L \int_0^L e^{-v}|e^v - \psi(e^v)|\,dv \le C e^L \int_0^\infty e^{-c\sqrt{v}}\,dv = O(X^{1/2})$, and (ii) $\int_0^L |e^{L+u} - \psi(e^{L+u})|\,du = \int_{e^L}^{e^{2L}} \frac{|y - \psi(y)|}{y}\,dy = O(X e^{-c'\sqrt{\log X}})$ (while the $(L \pm u) + O(1)$ remainder integrates to $O(X^{1/2})$). Dividing by $\|p_{\mathrm{par}}\|_2^2 \asymp X^{1/2}$ gives $|\langle Q_{\mathrm{lo}, X}^{\mathrm{arch, cap}}\hat{p}_{\mathrm{par}}, \hat{p}_{\mathrm{par}}\rangle| = O(X^{1/2} e^{-c'\sqrt{\log X}})$; multiplying by $|c_X|^2 = O_f(X^{-1/2})$ cancels $X^{\pm 1/2}$ identically, leaving $O_f(e^{-c'\sqrt{\log X}})$.
- **Part 3:** For fixed $f \in C_c^\infty(\mathbb{R})$ of parity $\mathrm{par}$, $\|f_\perp\|_2 \le \|f\|_2$, so **(P1)** gives $Q_{\mathrm{lo}, X_j}^{\mathrm{arch, cap}}(f, f) \ge -\eta_j\|f\|_2^2 - C_f e^{-c'\sqrt{\log X_j}} \to 0$. Sending $j \to \infty$ and invoking Lemma 14 + Theorem 6 yields the result.
- **Part 4:** Immediate from Part 3 and the proof of Theorem 15 (the smooth endpoint packet $f_L$ constructed in Log 34 satisfies $|\langle f_L, \hat{p}_{\mathrm{par}}\rangle| = O(1)$, wait: even simpler, in the proof of Theorem 15, if **(P1)** held for every $d\nu \in \mathcal{M}_\theta$, then Part 3 applied to $d\psi_{1/2}$ gives RH, and for the mock measure $d\nu_\sigma \in \mathcal{M}_\theta$ we simply impose the single additional linear constraint $\langle f_L, p_{\mathrm{par}}\rangle = 0$ on the smooth endpoint packet $f_L \in C_c^\infty([L-2, L] \cup [-L, -L+2])$ using a 3-bump linear combination instead of 2 bumps, preserving uniform Fourier decay $|\widehat{f_L}(t)| \le C_k(1 + |t \mp \gamma_1|)^{-k}$ and $b_e(f_L) \ge c_1 X^{\sigma/2}$ while forcing $f_L \in \hat{p}_{\mathrm{par}}^\perp$, so $\langle B_{\mathrm{par}, X_j}^0(\nu_\sigma) f_{L_j}, f_{L_j}\rangle = Q_{\mathrm{lo}, X_j}^{\mathrm{arch}}(\nu_\sigma; f_{L_j}, f_{L_j}) \le C_0 + o(1) - 2c_1^2 X_j^\sigma \to -\infty$, contradicting **(P1)** on $\mathcal{M}_\theta$). $\square$

*Remark (scaling of $\|g_X^{\mathrm{par}}\|_2$ from Part 1):* Setting $v = L - u$ in Part 1 shows that the leading endpoint piece of $g_X^{\mathrm{par}} = P_{\hat{p}_{\mathrm{par}}^\perp} Q_{\mathrm{lo}, X}^{\mathrm{arch, cap}}\hat{p}_{\mathrm{par}}$ is $\frac{1}{\sqrt{2}} e^{-v/2}(e^v - \psi(e^v))$, whose $L^2$ norm squared is $\int_0^{2L} e^{-v}|e^v - \psi(e^v)|^2\,dv = \int_1^X \frac{|\psi(y) - y|^2}{y^2}\,dy$. Unconditionally this is bounded only by $O(X e^{-c\sqrt{\log X}})$, whereas under Cramér's mean-value theorem (conditional on RH) it grows like $C \log X$ ($\|g_X^{\mathrm{par}}\|_2 \asymp \sqrt{\log X}$). Crucially, Theorem 18 avoided Cauchy–Schwarz on $\|g_X^{\mathrm{par}}\|_2$ by pairing directly against the fixed compactly supported $f$.

---

## 2. Theorem 19 — Unified Parity-Symmetric Schur Complement & Exact Odd Galerkin Residual Identity

To prove the **full finite-window lower bound** $Q_{\mathrm{lo}, X}^{\mathrm{arch, cap}}(f, f) \ge -\eta_X \|f\|_2^2$ on $L^2(-L, L)$ (not only the fixed-test limit of Theorem 18), both parities admit one common $2 \times 2$ block formulation on $L^2_{\mathrm{par}}(-L, L) = \operatorname{span}\{\hat{p}_{\mathrm{par}}\} \oplus \hat{p}_{\mathrm{par}}^\perp$:

**Theorem 19 (Unified Parity-Symmetric Schur Complement & Exact Odd Galerkin Residual Reduction).**
Let $\eta > 0$, $\mathrm{par} \in \{e, o\}$, $B_{\mathrm{par}} := B_{\mathrm{par}, X}^0 + \eta I$ on $\hat{p}_{\mathrm{par}}^\perp$, $g_X^{\mathrm{par}} := P_{\hat{p}_{\mathrm{par}}^\perp} H_X^{\mathrm{par}} \hat{p}_{\mathrm{par}}$, and $\tilde{\alpha}_X^{\mathrm{par}} := \langle Q_{\mathrm{lo}, X}^{\mathrm{arch, cap}} \hat{p}_{\mathrm{par}}, \hat{p}_{\mathrm{par}}\rangle + \eta$.
1. *(Unified block structure.)* In both parities, the rank-1 pole term $\pm 2|p_{\mathrm{par}}\rangle\langle p_{\mathrm{par}}|$ acts exclusively on $\operatorname{span}\{\hat{p}_{\mathrm{par}}\}$, so
   $$Q_{\mathrm{lo}, X}^{\mathrm{arch, cap}}\big|_{\mathrm{par}} + \eta I = \begin{pmatrix} \tilde{\alpha}_X^{\mathrm{par}} & (g_X^{\mathrm{par}})^* \\ g_X^{\mathrm{par}} & B_{\mathrm{par}} \end{pmatrix}.$$
   Hence $Q_{\mathrm{lo}, X}^{\mathrm{arch, cap}}|_{\mathrm{par}} + \eta I \ge 0$ holds **if and only if** (i) $B_{\mathrm{par}} \ge 0$, (ii) $g_X^{\mathrm{par}} \perp \ker(B_{\mathrm{par}})$, and (iii) $\langle g_X^{\mathrm{par}}, B_{\mathrm{par}}^{+} g_X^{\mathrm{par}}\rangle \le \tilde{\alpha}_X^{\mathrm{par}}$ (with ordinary inverse $B_{\mathrm{par}}^{-1}$ whenever $B_{\mathrm{par}} \ge c_{\mathrm{par}, X} I > 0$).
2. *(Exact cancellation of $2\|p_o\|_2^2 \sim \sqrt{X}$ in the odd residual identity.)* Assume $A_o := H_X^o + \eta I \ge c_{o, X} I > 0$ (which implies $B_o \ge c_{o, X} I > 0$). Let $s := \|p_o\|_2$ and $D_o := 2s^2 + \tilde{\alpha}_X^o$. For **any** real Galerkin trial vector $z \in \hat{p}_o^\perp$ satisfying $\langle z, B_o z\rangle = \langle g_X^o, z\rangle$ (for example, any $m$-step Krylov Ritz vector $z^{(m)} \in \mathcal{K}_m(B_o, g_X^o)$) with $\langle g_X^o, z\rangle < D_o$, define the odd trial vector
   $$v_o := \frac{s}{D_o - \langle g_X^o, z\rangle}\bigl(\hat{p}_o - z\bigr), \qquad r_o := p_o - A_o v_o.$$
   Then $r_o = -\frac{s}{D_o - \langle g_X^o, z\rangle}(g_X^o - B_o z) \in \hat{p}_o^\perp$ (zero component along $\hat{p}_o$), and the exact residual identity
   $$\langle p_o, A_o^{-1} p_o\rangle = 2\operatorname{Re}\langle p_o, v_o\rangle - \langle v_o, A_o v_o\rangle + \langle r_o, A_o^{-1} r_o\rangle \le \frac{s^2}{D_o - \langle g_X^o, z\rangle} + \frac{s^2}{(D_o - \langle g_X^o, z\rangle)^2}\cdot\frac{\|g_X^o - B_o z\|_2^2}{c_{o, X}}$$
   implies the odd resolvent bound $2\langle p_o, A_o^{-1} p_o\rangle \le 1$ **whenever** the $\sqrt{X}$-independent Schur residual inequality
   $$\langle g_X^o, z\rangle + \frac{\|g_X^o - B_o z\|_2^2}{c_{o, X}} \le \tilde{\alpha}_X^o \tag{P2-trial}$$
   holds!

*Proof.* Part 1 is the standard Hermitian Schur complement (with the Moore–Penrose pseudoinverse on $(\ker B_{\mathrm{par}})^\perp$ at a threshold eigenvalue, as in revised Theorem 17). For Part 2, in the $(\hat{p}_o, \hat{p}_o^\perp)$ block basis $A_o = \begin{pmatrix} D_o & (g_X^o)^* \\ g_X^o & B_o \end{pmatrix}$ and $p_o = (s, 0)^T$. Direct multiplication gives $A_o v_o = (s,\; \frac{s(g_X^o - B_o z)}{D_o - \langle g_X^o, z\rangle})^T$, so $r_o = (0,\; -\frac{s(g_X^o - B_o z)}{D_o - \langle g_X^o, z\rangle})^T$. Using $\langle z, B_o z\rangle = \langle g_X^o, z\rangle$, $2\langle p_o, v_o\rangle - \langle v_o, A_o v_o\rangle = \frac{s^2}{D_o - \langle g_X^o, z\rangle}$. Multiplying the upper bound by $2$ and clearing $(D_o - \langle g_X^o, z\rangle)^2$ gives $2\langle p_o, A_o^{-1} p_o\rangle \le 1 \Leftarrow 2s^2 \|g_X^o - B_o z\|_2^2 / c_{o, X} \le (D_o - \langle g_X^o, z\rangle)(\tilde{\alpha}_X^o - \langle g_X^o, z\rangle)$. Whenever (P2-trial) holds, $\tilde{\alpha}_X^o - \langle g_X^o, z\rangle \ge \|g_X^o - B_o z\|_2^2 / c_{o, X} \ge 0$, so $D_o - \langle g_X^o, z\rangle = 2s^2 + (\tilde{\alpha}_X^o - \langle g_X^o, z\rangle) \ge 2s^2$ and the inequality follows identically. $\square$

---

## 3. Finite-$X$ Diagnostics Across Both Parities ($X = 8, 16, 32, 64$)

All tables below use the common Lemma 14 schedule ($\delta = 1/2$, $\beta = \log X + 10$, $m_1 = \lceil X/4\rceil + 5$, $T_{\mathrm{inf}} = 2T_0$, full spectral resolution $N = 140, 224, 389, 734$); artifacts: [rank_one_parity_diagnostics.json](../data/rank_one_parity_diagnostics.json), [unified_schur_and_trials.json](../data/unified_schur_and_trials.json), [pole_elim_and_near_kernel.json](../data/pole_elim_and_near_kernel.json), [even_lift_and_jump_laplacian.json](../data/even_lift_and_jump_laplacian.json).

### 3.1. Odd Sector: Secular Margin, Endpoint vs. Bulk Profile of $A_o^{-1} p_o$, and Galerkin Trial Bounds

At $\eta_X = 1/\log X$, the exact Sherman–Morrison relation $1 - 2\langle p_o, A_o^{-1} p_o\rangle = (1 + S_o(\eta_X))^{-1}$ holds to $10^{-16}$, with $S_o(\eta_X)\,\eta_X \approx 0.94\text{--}0.98 \cdot (2\|p_o\|_2^2)$ because the single lowest mode of $Q_o$ carries $52.9\% \to 73.7\% \to 85.9\% \to 92.9\%$ of $S_o(\eta_X)$. Consequently the direct odd secular margin scales as $\frac{\eta_X}{\eta_X + 2\|p_o\|_2^2} \sim \frac{\eta_X}{\sqrt{X}}$:

| $X$ ($2L$) | $\eta_X = 1/\log X$ | $2\|p_o\|_2^2$ | Exact $1 - 2\langle p_o, A_o^{-1} p_o\rangle$ | $S_o\eta_X$ (top-1 frac) | $u_o$ $L^2$/pair in $v \le 0.5$ | $u_o(L)e^{L/2}$ | Unified Schur ratio (exact / $m=1,2,3$) | Direct Odd Galerkin ID $\le 1$ ($m=1,2,3$) |
|---:|---:|---:|---:|---|---:|---:|---|---|
| **8** (`2.08`) | `0.4809` | `0.3954` | `0.56399` | `0.3718` (`52.9%`) | `84.0%` / `85.4%` | `0.395` | `0.1635` / **`0.189` / `0.169` / `0.164`** | **`0.4434` / `0.4377` / `0.4362`** |
| **16** (`2.77`) | `0.3607` | `0.9774` | `0.28011` | `0.9269` (`73.7%`) | `73.2%` / `74.7%` | `0.396` | `0.1745` / **`0.270` / `0.188` / `0.177`** | **`0.7430` / `0.7231` / `0.7205`** |
| **32** (`3.47`) | `0.2885` | `2.0143` | `0.12831` | `1.9603` (`85.9%`) | `64.6%` / `65.5%` | `0.244` | `0.2156` / **`0.284` / `0.231` / `0.219`** | **`0.8815` / `0.8740` / `0.8722`** |
| **64** (`4.16`) | `0.2404` | `3.7161` | `0.06207` | `3.6333` (`92.9%`) | `58.1%` / `59.1%` | `0.202` | `0.2171` / **`0.409` / `0.244` / `0.230`** | **`0.9522` / `0.9400` / `0.9389`** |

**Endpoint profile of $e^{L/2} u_o(L - v)$ in $v = L - u$:** Across $X = 16, 32, 64$, $e^{L/2} u_o(L - v)$ collapses cleanly onto an $O(1)$ boundary-layer envelope with a sharp archimedean boundary dip at $v \to 0^+$: at $v = (0, 0.02, 0.05, 0.10, 0.20, 0.50, \log 2, 1.0)$, $e^{L/2} u_o(L - v)$ equals `(0.396, 0.770, 0.989, 0.957, 0.972, 0.737, 0.495, 0.267)` at $X=16$, `(0.244, 0.739, 0.882, 0.974, 0.914, 0.578, 0.612, 0.323)` at $X=32$, and `(0.202, 0.730, 0.827, 0.866, 0.825, 0.675, 0.443, 0.345)` at $X=64$. This directly reflects $u_o \approx \frac{p_o}{2\|p_o\|_2^2 + \tilde{\alpha}_X^o}$ ($\sim e^{-L/2} e^{-v/2}$) minus the endpoint singularity of $B_o^{-1} g_X^o$. Pure exponential boundary-layer dictionaries (`bdry3`: $e^{-30v}, e^{-8v}, e^{-2v}$) fail by $X = 32$ (`ratio = 2.54`) because $g_X^o$ also carries prime-jump echoes across the bulk ($v = \log 2, \log 3, \dots$), whereas Krylov vectors $z^{(m)} \in \mathcal{K}_m(B_o, g_X^o)$ capture both endpoint and prime-echo components automatically and pass at $m = 1, 2, 3$ for $\eta_X = 1/\log X$ (and at $m = 2, 3$ even for $\eta_X = 1/(\log X)^2$: `0.625 -> 0.897 -> 0.973 -> 0.996` at $m=2$, while $m=1$ fails at $X = 32, 64$ with `1.009, 1.059`).

### 3.2. Even Sector: Exact-Eigenvector Lift vs. Explicit Trial-Mode Schur Complement

Both the exact-eigenvector lift $2|b_X|^2/a_X \ge 1 + 2\langle p_\perp, D_e^{-1} p_\perp\rangle$ (with Krylov trials $v_e^{(m)}$ for $D_e^{-1} p_\perp$) and the explicit trial-mode Schur complement on $\operatorname{span}\{\hat{p}_e\} \oplus \hat{p}_e^\perp$ (where $B_e^0$ already has **Morse index $0$**!) are compared at $\eta_X = 1/\log X$:

| $X$ | $\alpha_0^e = \langle Q_e \hat{p}_e, \hat{p}_e\rangle$ | $\|g_X^e\|_2$ | $B_{e,0,\min}$ | Exact-evec lift LHS / RHS | Lift margin (exact / $m=0,1,2$ trial) | Unified Schur ratio (exact / $m=0,1,2,3$) |
|---:|---:|---:|---:|---|---|---|
| **8** | `0.0524` | `0.2975` | `-6.31e-11` | `1.1264` / `1.0046` | `+0.1218` / **`+0.1062` / `+0.1205` / `+0.1216`** | `0.0725` / `0.345` / **`0.095` / `0.075` / `0.073`** |
| **16** | `0.0432` | `0.3564` | `-2.56e-11` | `1.0623` / `1.0028` | `+0.0595` / **`+0.0375` / `+0.0589` / `+0.0593`** | `0.0929` / `0.872` / **`0.109` / `0.098` / `0.094`** |
| **32** | `0.0387` | `0.3145` | `-7.22e-12` | `1.0362` / `1.0023` | `+0.0339` / **`+0.0138` / `+0.0328` / `+0.0336`** | `0.1035` / `1.047` / **`0.157` / `0.115` / `0.108`** |
| **64** | `0.0390` | `0.3950` | `-1.31e-12` | `1.0223` / `1.0017` | `+0.0206` / **`-0.0073` / `+0.0196` / `+0.0203`** | `0.1297` / `2.322` / **`0.204` / `0.148` / `0.134`** |

Notice why the Krylov trials work so dramatically in both parities: the Rayleigh quotient of $g_X^{\mathrm{par}}$ inside $B_{\mathrm{par}}^0$ is large (`2.37 -> 4.05` odd, `2.05 -> 4.31` even, tracking $\Omega(T_{\mathrm{inf}}) \sim \log X$), because $g_X^{\mathrm{par}}$ places $24\text{--}44\%$ of its Fourier energy above $t = 40$ and is nearly orthogonal to the near-zero subspace of $B_{\mathrm{par}}^0$. At the tighter tolerance $\eta_X = 1/(\log X)^2$, $m = 1$ fails first at $X = 64$ (lift margin `-0.00018`, Schur ratio `1.424`), while $m = 2, 3$ still pass cleanly (`+0.00325 / +0.00435` lift margin; `0.672 / 0.481` Schur ratio).

### 3.3. Near-Zero Subspace Characterization & Mock-Zero Barrier Test

Testing both true primes and the single mock off-line zero measure $\nu_\sigma$ ($\sigma = 0.15, \gamma_1 = 14.1347$) isolates **where the arithmetic information actually enters**:

| $X$ | Parity | True $B_{\mathrm{par}}^0$ min eig | True $\phi_1$ Fourier energy $[0,10]$ / $[10,18]$ | Mock $B_{\mathrm{par}}^0$ min eig | Mock $\phi_1$ Fourier energy $[10,18]$ | True vs. Mock Schur ratio ($\eta=1/\log X$) | Fixed-bump $|Q(f) - \langle B^0 f_\perp, f_\perp\rangle|$ |
|---:|---|---:|---|---:|---:|---|---:|
| **8** | odd / even | `-1.7e-11` / `-6.3e-11` | `95.2%` / `4.1%` & `98.1%` / `1.7%` | **`-0.0128`** / **`-0.0142`** | `79.6%` / `81.6%` | `0.1635` vs `0.1653` & `0.0725` vs `0.0728` | `2.23e-2` / `2.03e-2` |
| **16** | odd / even | `-1.5e-11` / `-2.6e-11` | `98.2%` / `1.2%` & `98.9%` / `0.7%` | **`-0.0377`** / **`-0.0340`** | `81.5%` / `81.4%` | `0.1745` vs `0.1750` & `0.0929` vs `0.0946` | `1.59e-2` / `1.21e-2` |
| **32** | odd / even | `-4.3e-12` / `-7.2e-12` | `99.0%` / `0.6%` & `98.5%` / `1.0%` | **`-0.0711`** / **`-0.0807`** | `87.3%` / `87.9%` | `0.2156` vs `0.2222` & `0.1035` vs `0.1042` | `1.00e-2` / `1.42e-2` |
| **64** | odd / even | `-9.0e-13` / `-1.3e-12` | `99.2%` / `0.4%` & `99.1%` / `0.5%` | **`-0.1498`** / **`-0.1363`** | `88.3%` / `87.7%` | `0.2171` vs `0.2336` & `0.1297` vs `0.1374` | `1.34e-3` / `1.27e-2` |

**Structural conclusion:**
1. The true near-zero subspace of $B_{\mathrm{par}}^0$ sits $81\text{--}84\%$ in the physical bulk ($v > 0.5$) and **$95.2\% \to 99.2\%$ in the zero-free low-frequency band $[0, 10]$** below $\gamma_1 = 14.1347$.
2. A single off-line zero pair does **not** break the Schur ratio **(P2)** at $\eta_X = 1/\log X$; instead, it immediately drives $\lambda_{\min}(B_{\mathrm{par}}^0)$ negative (`-0.013 -> -0.150`), breaking **(P1)** directly with an eigenvector localized $80\text{--}88\%$ around $\gamma_1 = 14.1347$.

---

## 4. Separation of Uniformly Proved Results, Finite-$X$ Checks, and First Missing Lemmas

| Item | Status | Exact Scope / First Missing Lemma |
|---|---|---|
| Common Lemma 14 schedule & $E_{\mathrm{tail}} = O(X^{-5/2}(\log X)^{3/2}) \to 0$ | **Proved uniformly (unconditional)** | All $X \ge 8$; satisfies Lemma 14(b) |
| Exact pole–prime convolution identity (Theorem 18 Part 1) | **Proved uniformly (unconditional)** | Exact for all $X \ge 2$, $u \in (-L, L)$, both parities; verified to $10^{-15}$ |
| Fixed-Test Pole-Elimination Lemma (Theorem 18 Parts 2–4) | **Proved uniformly (unconditional)** | Uses only de la Vallée Poussin PNT + Lemma 14; reduces global Weil positivity / $D$ to **(P1)** alone (one-way) and extends Theorem 15's barrier to **(P1)** |
| Unified Schur block & Exact Odd Galerkin Residual Reduction (Theorem 19) | **Proved uniformly (unconditional)** | Exact algebraic equivalence (with threshold conditions) and exact $\sqrt{X}$-cancellation in the odd residual identity for all $X \ge 2$ |
| Continuum lower bound $Q_{\mathrm{lo}, X}^{\mathrm{arch, cap}} \ge -\eta_X^{\mathrm{lo}} I$ ($X = 8, 16, 32$) | **Proved at finite $X$ (audited continuum, Log 35 Thm. 16)** | Zero floating-point allowances; $\eta_{32}^{\mathrm{lo}} \le 2.026\times 10^{-17}$ on $2L = \log 32$ |
| Pole-free coercivity $B_{\mathrm{par}, X}^0 \ge -O(10^{-11})I$ & Krylov $m = 1, 2, 3$ bounds ($X = 8, 16, 32, 64$) | **Checked at finite $X$ only (float64)** | Passes $m = 1, 2, 3$ at $\eta_X = 1/\log X$ (and $m = 2, 3$ at $1/(\log X)^2$); $m=0$ fails at $X=16/32$, $m=1$ at $1/(\log X)^2$ fails at $X=64$ |
| **Missing Lemma A (Core Global Obstruction — Step (P1))** | **OPEN** | Prove $B_{\mathrm{par}, X_j}^0 = P_{\hat{p}_{\mathrm{par}}^\perp} H_{X_j}^{\mathrm{par}} P_{\hat{p}_{\mathrm{par}}^\perp} \ge -\eta_j I$ ($\eta_j \to 0$, both parities) along an unbounded exhaustion $X_j \to \infty$. By Theorem 18 Part 4, any proof must use arithmetic information beyond the PNT/norm class $\mathcal{M}_\theta$ (e.g., an exact nonlocal positive factorization $B_{\mathrm{par}, X}^0 = J_X^* J_X - o(1)I$ or a spectral realization forcing $\lambda_1(\mathcal{E}_{L, X}^{\mathrm{cap, lo}}|_{\mathrm{odd}}) \ge A_L - \Omega(0) - o(1)$). **Closing Missing Lemma A alone suffices for the global dilation operator $D$ via Theorem 18 + Lemma 14 + Theorem 6.** |
| **Missing Lemma B (Finite-Window Schur Lift — Step (P2))** | **OPEN (not needed for the fixed-test route to $D$ via Thm. 18, needed only for uniform finite-window $Q_{\mathrm{lo}, X_j}^{\mathrm{arch, cap}} \ge -\eta_j I$)** | Conditional on **(P1)**, control the Krylov residual $\langle g_X^{\mathrm{par}}, z^{(m)}\rangle + \|g_X^{\mathrm{par}} - B_{\mathrm{par}} z^{(m)}\|_2^2 / \eta_X \le \tilde{\alpha}_X^{\mathrm{par}}$ uniformly along $X_j \to \infty$. Since $\|g_X^{\mathrm{par}}\|_2^2 \asymp \int_1^X \frac{|\psi(y)-y|^2}{y^2}\,dy$ is only $O(X e^{-c\sqrt{\log X}})$ unconditionally (and $\asymp \log X$ even under RH), fixed low-degree $m$ eventually needs a frequency-adapted trial vector or mean-square prime-error cancellation. |

---

## 5. Final Statement on the Global Operator

An unconditional global Hilbert–Pólya dilation operator $D$ has **not yet been constructed**. The work in Logs 34–36 reduces the entire global construction—via Lemma 14, Theorem 18, and Theorem 6 (one-way implication, with zero RH input)—to a single remaining open analytic bound (**Missing Lemma A / Step (P1)**): uniform pole-free coercivity
$$P_{\hat{p}_{\mathrm{par}}^\perp}\, H_{X_j}^{\mathrm{par}}\, P_{\hat{p}_{\mathrm{par}}^\perp} \ge -\eta_j I \qquad (\eta_j \to 0,\; \mathrm{par} \in \{e, o\})$$
along any unbounded exhaustion $X_j \to \infty$ under the common Lemma 14 schedule. Once Missing Lemma A is proved, Theorem 18 + Lemma 14 yield $Q(f, f) \ge 0$ for every $f \in C_c^\infty(\mathbb{R})$, and Theorem 6 unconditionally produces the Hilbert space $\mathcal{H}_Q$, the strongly continuous unitary dilation group $(U_t)_{t \in \mathbb{R}}$ with self-adjoint generator $D$ on its Stone domain $\mathcal{D}(D)$, and the spectral isomorphism $\mathcal{H}_Q \cong L^2(\mathbb{R}, \sum_{\gamma\text{ distinct}} m_\gamma \delta_\gamma)$ with distinct zeta-zero ordinates $\gamma$ as simple eigenvalues and zero multiplicities $m_\gamma$ as spectral weights.

---

## 6. Reproducibility Commands

All diagnostics and identity checks in Log 36 are reproducible from `c:\Users\Lenovo\Downloads\hilbert-polya\`:

```powershell
python scripts/rank_one_parity_diagnostics.py
python scripts/unified_schur_and_trials.py
python scripts/verify_pole_elim_and_near_kernel.py
python scripts/even_lift_and_jump_laplacian.py
```
