# Subexponential Growth for One Exact Dilation Orbit: Green–Laplace Reduction and Bilinear Obstruction

**Verdict.** I did **not** prove $E(v) \ll_\varepsilon e^{2\varepsilon v}$, did **not** obtain a fixed exponent $\beta < \frac12$ (a zero-free strip), and did **not** upgrade the Krein-space dilation generator $D_{\mathcal{K}}$ of Theorem 22 ([Log 48](48_audit_of_logs_39_to_47_and_krein_operator_verdict.md)) to a Hilbert-space self-adjoint operator $D$.

Four concrete, audited results establish the exact state of this route:

1. **Strongest unconditional bound on $E(v)$.** Combining the dyadic seed tail with the proved Vinogradov–Korobov zero-free region gives
   $$E(v) \ll \exp\!\left(v - c\,v^{3/4}(\log v)^{-1/4}\right) \qquad (v \ge 3)$$
   for an absolute constant $c > 0$. This saves a subexponential factor at the classical exponential rate $2\beta = 1$ ($\beta = \frac12$), not a fixed $\beta < \frac12$.
2. **Exact 1D Green–Laplace identity and finite-prime boundary theorem (Route 1).** Regularizing $\mu = (2\pi)^{-1}\Delta\log|\Xi|$ on $[-T_k, T_k]\times[-b, b]$, sending $\varepsilon \downarrow 0$, then $T_k \to \infty$, then $b \downarrow \frac12$, and integrating by parts once in $y$ cancels the artificial $O(v e^{2bv})$ boundary blowup identically and yields
   $$E(v) = 2\cosh(v)\,M\!\left(\tfrac12\right) - 4v\int_0^{1/2}\sinh(2vy)\,M(y)\,dy - 2\int_0^{1/2}\cosh(2vy)\,|Q_0(y)|\,dy.$$
   Every term has a definite sign on $|y| \le \frac12$ because $k > 0$ implies $\log|\Xi(x+iy)| \le -\log 2 < 0$. Moreover, $M(b)$ for every $b \ge \frac12$ is an **exact finite sum over only the five prime powers $n \in \{2, 3, 4, 5, 7\}$** plus an explicit archimedean integral (verified to $1.3 \times 10^{-8}$ at $b = 0.55$, and the full identity verified to $4.1 \times 10^{-7}$ across nearly four orders of magnitude of cancellation at $v = 4.0$ in [verify_green_orbit_energy.py](../scripts/verify_green_orbit_energy.py)).
3. **Exact first uncontrolled term on Route 1 and positive-kernel counterexample.** Dropping the strictly negative interior integrals gives only $E(v) \le 2\cosh(v)M(\frac12) \sim M(\frac12)e^v$ ($\beta = \frac12$), and keeping the $Q_0$-integral alone only saves $O(v^{-1}e^v)$. Beating $\beta = \frac12$ requires an independent **lower bound** on $M(y)$ for $y \in (\beta, \frac12)$ inside the critical strip (the first uncontrolled term is $-4v\int_\beta^{1/2}\sinh(2vy)M(y)\,dy$). An explicit positive-kernel counterexample $k_{\mathrm{mock}}(u) > 0$ satisfying evenness, rapid decay, and $|\Xi_{\mathrm{mock}}(x+iy)| \le \frac12$ on $|y| \le \frac12$ has off-line zeros at $\operatorname{Im} z = \pm\operatorname{arcosh}(2)/a \uparrow \frac12$, proving that the modular positivity and strip-maximum properties of $k$ alone cannot yield any fixed $\beta < \frac12$.
4. **Complete joint Cauchy–Schwarz obstruction on Log 43's Vaughan Type II remainder (Route 2).** Auditing **both** Cauchy–Schwarz orders on $T(x) = \sum_{m > q^a}\Lambda(m)\sum_{r > D} b_D(r)h(mr/x) + O_{a, B}(x^{-B})$ closes the remaining bilinear gap left open in [Log 43](43_vaughan_prime_sum.md):
   - **Order 2** (Cauchy–Schwarz in $r$, preserving inner prime cancellation) dominates Log 43's row majorant $E_\sigma(x)$ pointwise, forcing the strictly wider zero-free strip $\operatorname{Re}\rho \le 1 - \delta/\theta$ for any power cutoff $q = x^\theta$ ($0 < \theta < 1$) and failing for every $\delta > 0$ at $q = \exp((\log x)^{2/3})$.
   - **Order 1** (Cauchy–Schwarz in $m$, preserving $b_D(r)$ cancellation) has all nonzero Poisson frequencies in $m$ of size $O_{a, B}(x^{-B})$ pointwise, while its exact zero frequency is governed by $\mathcal{M}\mathcal{J}_D(s) = (1 - M_D(s)\zeta(s))\mathcal{M}h(s)$. A direct Cauchy–Schwarz evaluation at any zeta zero $\rho = \beta_0 + i\gamma_0$ ($\beta_0 < 1$, $\mathcal{M}h(\rho) \neq 0$) proves **for all sufficiently large $x$** that
     $$\max_{q^a/2 \le M \le 2e^2 q} \mathcal{C}_1(x; M, D) \ge c_{\rho, a}\,|\mathcal{M}h(\rho)|\,\sqrt{\log q}\;x^{\beta_0}\,q^{a(1 - \beta_0)}.$$
     Thus at balanced cutoffs $q = x^{2/3}$ ($a \in (\frac12, 1)$), even the verified first critical-line zero ($\beta_0 = \frac12$) forces $\max_M \mathcal{C}_1 \gg \sqrt{\log x}\,x^{1/2 + a/3} > x^{2/3}\sqrt{\log x}$, and any fixed saving $\delta$ requires the strictly wider strip $\operatorname{Re}\rho \le 1 - \delta/(1 - 2a/3) < 1 - 3\delta/2$. At $q = \exp((\log x)^{2/3})$, saving $\delta$ requires $\operatorname{Re}\rho \le 1 - \delta$ (circular zero exclusion, equivalent to $L^2$-mollification of $1 - M_D\zeta$ on $\operatorname{Re} s = 1 - \delta$).

---

## 1. Short Implication: Orbit Energy Bound $\implies$ Zero-Free Strip / Self-Adjoint Upgrade

Let $g = D_0 \phi \in \mathcal{D}_0 = D_0 C_c^\infty(\mathbb{R})$ be the compact pole-free dyadic seed of [Log 40](40_signed_discrepancy_and_pole_free_tests.md)–[Log 41](41_single_seed_signed_prime_sum.md), supported in $[-1, 1]$, with Fourier transform
$$G(z) = \widehat{g}(z) = \left(z^2 + \frac14\right) P(z), \qquad P(z) = \prod_{j \ge 1}\operatorname{sinc}(2^{-j} z).$$
In the ambient Hilbert space $\mathcal{H} = L^2(\mathbb{C}, \mu)$ of Theorem 22 ([Log 48](48_audit_of_logs_39_to_47_and_krein_operator_verdict.md)), where $\mu = \frac{1}{2\pi}\Delta\log|\Xi| = \sum_{\rho\text{ distinct}} m_\rho \delta_{z_\rho}$ with $z_\rho = (\rho - \frac12)/i = \gamma - i(\operatorname{Re}\rho - \frac12)$ and $U_v F(z) = e^{-ivz} F(z)$, the positive ambient orbit energy is
$$E(v) := \|U_v Jg\|_{\mathcal{H}}^2 = \int_{\mathbb{C}} e^{2v\operatorname{Im} z} |G(z)|^2\,d\mu(z) = \sum_{\rho\text{ distinct}} m_\rho\,e^{2v\operatorname{Im} z_\rho}\,|G(z_\rho)|^2, \qquad v \ge 0. \tag{1}$$

**Proposition 1 (Single-orbit detection and upgrade).**
1. *(Zero-free strip.)* If $E(v) \ll e^{2\beta v}$ as $v \to +\infty$ for a fixed $\beta \in [0, \frac12)$, then every nontrivial zero $\rho$ of $\zeta(s)$ satisfies $\frac12 - \beta \le \operatorname{Re}\rho \le \frac12 + \beta$.
2. *(Global self-adjoint upgrade.)* If $E(v) \ll_\varepsilon e^{2\varepsilon v}$ for every $\varepsilon > 0$, then RH holds, $\operatorname{supp}(\mu) \subseteq \mathbb{R}$, the reflection $\mathcal{R} = I$ on $\mathcal{H}$, $\mathcal{B}(Jf, Jg) = \langle Jf, Jg\rangle_{\mathcal{H}} = Q(f, g)$ is positive definite, $U_v$ is a strongly continuous unitary group on $\mathcal{H}$, and the Krein-space dilation generator $D_{\mathcal{K}}$ of Theorem 22 is Hilbert-space self-adjoint with $\sigma(D) = \{\gamma \in \mathbb{R} : \zeta(\frac12 + i\gamma) = 0\}$.

*Proof.* Every factor $\operatorname{sinc}(2^{-j}z)$ vanishes only on $\mathbb{R} \setminus \{0\}$ (at $2^j\pi\mathbb{Z}\setminus\{0\}$), and $z^2 + \frac14$ vanishes only at $z = \pm i/2$ (corresponding to $s = 1, 0$). Every nontrivial zero $\rho = \sigma + i\gamma$ lies in the open strip $0 < \sigma < 1$, so $|\operatorname{Im} z_\rho| = |\sigma - \frac12| < \frac12$. If any nontrivial zero had $\sigma > \frac12 + \beta$ (or $\sigma < \frac12 - \beta$, using functional-equation symmetry $\rho \leftrightarrow 1 - \bar\rho$), then the conjugate node $\bar z_\rho = \gamma + i|\sigma - \frac12|$ lies in $\operatorname{supp}(\mu)$ with multiplicity $m_\rho \ge 1$, $\operatorname{Im} \bar z_\rho = |\sigma - \frac12| \in (\beta, \frac12)$, and therefore **$G(\bar z_\rho) \neq 0$**. Since every summand in (1) is nonnegative,
$$E(v) \ge m_\rho\,|G(\bar z_\rho)|^2\,e^{2|\sigma - 1/2|v} \qquad (\forall v \ge 0).$$
Dividing by $e^{2\beta v}$ diverges as $v \to +\infty$, contradicting $E(v) \ll e^{2\beta v}$. Sending $\beta = \varepsilon \downarrow 0$ forces $\operatorname{Im} z_\rho = 0$ for every node, which yields $\mathcal{R} = I$ and upgrades $D_{\mathcal{K}}$ to a Hilbert-space self-adjoint operator $D$ by Theorem 22, Part 4 ([Log 48](48_audit_of_logs_39_to_47_and_krein_operator_verdict.md)). $\square$

---

## 2. Strongest Unconditional Upper Bound on $E(v)$

**Proposition 2 (Unconditional Vinogradov–Korobov bound).** There exists an absolute constant $c > 0$ such that
$$E(v) \ll \exp\!\left(v - c\,v^{3/4}(\log v)^{-1/4}\right) \qquad (v \ge 3). \tag{2}$$

*Proof.* For $z = t + iu$ with $|u| \le \frac12$ and $|t| \ge 2$, write $Y = \log|t|$. As proved in [Log 41, §3](41_single_seed_signed_prime_sum.md), bounding the first $\lfloor Y/\log 2\rfloor$ sinc factors by $2^j/|t|$ and the remaining factors by $|\operatorname{sinc}(w)| \le e^{|\operatorname{Im} w|}$ gives $|P(z)| \le \exp(-Y^2/(2\log 2) + O(Y))$, hence
$$|G(t + iu)|^2 \le \exp\!\left(-\frac{(\log|t|)^2}{\log 2} + O(\log|t|)\right) \qquad (|u| \le \tfrac12,\; |t| \ge 2).$$
With $N(T) = O(T\log T)$, the series $E(0) = \sum_\rho m_\rho |G(z_\rho)|^2$ converges absolutely, and for any fixed $c_1 < 1/\log 2$ (e.g. $c_1 = 1$), the tail above height $e^Y$ satisfies $\sum_{|\gamma| > e^Y} m_\rho |G(z_\rho)|^2 \ll e^{-c_1 Y^2}$.

By the Vinogradov–Korobov zero-free region (and classical nonvanishing on $\operatorname{Re} s = 1$ for bounded $|\gamma|$), there is an absolute $c_0 > 0$ such that every nontrivial zero $\rho = \sigma + i\gamma$ satisfies
$$\max(\sigma, 1 - \sigma) \le 1 - \frac{c_0}{(\log(|\gamma| + 3))^{2/3}(\log\log(|\gamma| + 3))^{1/3}}.$$
Hence for $|\gamma| \le e^Y$, $2v\operatorname{Im} z_\rho \le v - 2c_0 v\,Y^{-2/3}(\log Y)^{-1/3}$, while for $|\gamma| > e^Y$ the trivial strip bound $\operatorname{Im} z_\rho < \frac12$ gives $2v\operatorname{Im} z_\rho < v$. Splitting (1) at $|\gamma| = e^Y$ gives
$$E(v) \ll e^v\left[E(0)\,\exp\!\left(-\frac{2c_0 v}{Y^{2/3}(\log Y)^{1/3}}\right) + \exp(-c_1 Y^2)\right].$$
Choosing $Y = v^{3/8}(\log v)^{-1/8}$ balances both exponents at $\asymp v^{3/4}(\log v)^{-1/4}$, proving (2). $\square$

The exponential order of (2) is still $2\beta = 1$ ($\beta = \frac12$), identical to the classical rate in [Log 41](41_single_seed_signed_prime_sum.md) for $|S(2v)|$.

---

## 3. Route 1: Planar Regularization, Exact 1D Green–Laplace Identity, and Modular Obstruction

### 3.1 Exact Laplacian and modular-theta sign bound on the closed strip

Write $z = x + iy$, $u(x, y) := \log|\Xi(x + iy)|$, and $F(x, y) := |G(x + iy)|^2$. Both $u$ and $F$ are even in $x$ and even in $y$ (since $g$ and $k$ are real and even). For the weighted test $\psi_v(x, y) := e^{2vy} F(x, y)$, a direct calculation using holomorphy of $G$ ($\Delta F = 4|G'|^2$, $\partial_y F = 2\operatorname{Re}(iG'\overline{G})$) gives the strictly positive Laplacian
$$\Delta\psi_v(z) = e^{2vy}\bigl(\Delta F + 4v\,\partial_y F + 4v^2 F\bigr) = 4 e^{2vy}\,\big|G'(z) - iv G(z)\big|^2 \ge 0. \tag{3}$$

From the modular theta representation $\Xi(z) = \int_{\mathbb{R}} k(u)\,e^{-izu}\,du$ with $k > 0$ even ([Log 41, §4](41_single_seed_signed_prime_sum.md)), every point $z = x + iy$ in the closed critical strip $|y| \le \frac12$ satisfies
$$|\Xi(x + iy)| = \left|\int_{\mathbb{R}} k(u)\,e^{yu}\,e^{-ixu}\,du\right| \le \int_{\mathbb{R}} k(u)\,\cosh(yu)\,du = \Xi(iy) \le \Xi\!\left(\tfrac{i}{2}\right) = \xi(1) = \frac12. \tag{4}$$
Consequently,
$$\log|\Xi(x + iy)| \le -\log 2 < 0 \qquad \text{for every } x \in \mathbb{R} \text{ and every } |y| \le \frac12. \tag{5}$$
In fact, because $\xi(\sigma) < 1$ on $[1, 3.8]$, $\log|\Xi(x + iy)| < 0$ persists slightly outside the critical strip (e.g. for all $|y| \le 0.55$).

### 3.2 Regularized Green identity and justified order of limits

Following [Log 45, eq. (1)](45_coupled_theta_form.md), set $u_\varepsilon(z) := \frac12\log(|\Xi(z)|^2 + \varepsilon^2)$ and $d\mu_\varepsilon := \frac{1}{2\pi}\Delta u_\varepsilon\,dA$. Fix $v \ge 0$ and $b > \frac12$. Because $N(k + 1) - N(k) = O(\log k)$, choose for each $k \ge 2$ a height $T_k \in [k, k + 1]$ whose vertical segments $x = \pm T_k$, $|y| \le b$ stay at distance $\gg (\log T_k)^{-1}$ from every zero of $\Xi$. On the rectangle $R_{T_k, b} = [-T_k, T_k]\times[-b, b]$, Green's second identity gives
$$\int_{R_{T_k, b}} \psi_v\,d\mu_\varepsilon = \frac{1}{2\pi}\int_{R_{T_k, b}} u_\varepsilon\,\Delta\psi_v\,dA + \frac{1}{2\pi}\int_{\partial R_{T_k, b}}\bigl(\psi_v\,\partial_n u_\varepsilon - u_\varepsilon\,\partial_n\psi_v\bigr)\,ds. \tag{6}$$

The order of limits is rigid and justified in three steps:

1. **$\varepsilon \downarrow 0$ at fixed $(T_k, b, v)$:** Because $\partial R_{T_k, b}$ avoids all zeros of $\Xi$, $u_\varepsilon \to u$ and $\nabla u_\varepsilon \to \nabla u$ uniformly on $\partial R_{T_k, b}$, $\int_{R_{T_k, b}}\psi_v\,d\mu_\varepsilon \to \sum_{|\operatorname{Re} z_\rho| < T_k} m_\rho e^{2v\operatorname{Im} z_\rho}|G(z_\rho)|^2$ by local weak convergence $\mu_\varepsilon \rightharpoonup \mu$, and the interior integral converges by dominated convergence since $u_\varepsilon$ is locally bounded by $\log|z - z_\rho|^{m_\rho} + O(1) \in L^1_{\mathrm{loc}}$.
2. **$T_k \to \infty$ at fixed $(b, v)$:** On the zero-avoiding vertical edges $x = \pm T_k$, $|y| \le b$, Hadamard/Borel–Carathéodory estimates give $|u| \ll T_k\log T_k$ and $|\nabla u| \ll (\log T_k)^2$, while $|G|^2 + |\nabla(|G|^2)| \ll_{b, N} T_k^{-N}$ for every $N$. Thus the vertical boundary integrals vanish as $T_k \to \infty$. By Stirling's estimate $u(x, y) = -\frac{\pi}{4}|x| + O_b(\log(|x|+2))$ off the zero disks, both horizontal boundary integrals and the interior integral converge absolutely.
   *(Why $v \to \infty$ must come last: at finite $T_k$, the vertical boundary error scales like $e^{2bv} T_k^{-N}$, so $T_k \to \infty$ must precede $v \to \infty$; likewise at fixed $\varepsilon > 0$, $u_\varepsilon$ smooths out the Dirac masses $\mu$ and distorts the exponential weights as $v \to \infty$.)*
3. **1D pushforward reduction and $b \downarrow \frac12$:** Define for every $y \in \mathbb{R}$ not containing a zero of $\Xi$:
   $$M(y) := \frac{1}{2\pi}\int_{\mathbb{R}}\Bigl(|G(x + iy)|^2\,\partial_y\log|\Xi(x + iy)| - \partial_y\bigl(|G(x + iy)|^2\bigr)\,\log|\Xi(x + iy)|\Bigr)\,dx, \tag{7}$$
   $$Q_0(y) := \frac{2}{\pi}\int_{\mathbb{R}} |G'(x + iy)|^2\,\log|\Xi(x + iy)|\,dx, \qquad L(y) := \frac{1}{\pi}\int_{\mathbb{R}} |G(x + iy)|^2\,\log|\Xi(x + iy)|\,dx. \tag{8}$$
   Here $M$ is odd in $y$, while $Q_0$ and $L$ are even in $y$, with $Q_0(y) < 0$ and $L(y) < 0$ on $|y| \le \frac12$ by (5). Expanding (3) in the 2D strip identity from Step 2 gives
   $$E(v) = 2\cosh(2bv)\,M(b) - 2v\sinh(2bv)\,L(b) + \int_{-b}^b e^{2vy}\,Q_0(y)\,dy + \frac{2v}{\pi}\int_{-b}^b e^{2vy}\!\left(\int_{\mathbb{R}} u\,\partial_y F\,dx\right)dy + \frac{2v^2}{\pi}\int_{-b}^b e^{2vy}\!\left(\int_{\mathbb{R}} u\,F\,dx\right)dy.$$
   Notice that the raw 2D boundary term $-2v\sinh(2bv)L(b) = +2v\sinh(2bv)|L(b)| \sim v|L(b)|e^{2bv}$ has an artificial factor of $v$. Integrating the $2v^2 e^{2vy} = v\,\partial_y(e^{2vy})$ term by parts once in $y$ yields a boundary term $+2v\sinh(2bv)L(b)$ that **cancels $-2v\sinh(2bv)L(b)$ identically**, leaving the exact 1D Green–Laplace identity:

**Theorem 23 (Exact 1D Green–Laplace identity and finite-prime boundary theorem).**
1. Let $\nu := \sum_{\rho\text{ distinct}} m_\rho |G(z_\rho)|^2 \delta_{\operatorname{Im} z_\rho}$ be the pushforward of $|G|^2\,d\mu$ onto $[-1/2, 1/2]$, so $E(v) = \int_{-1/2}^{1/2} e^{2vy}\,d\nu(y)$. In $\mathcal{D}'(\mathbb{R})$,
   $$M'(y) = \nu(y) - Q_0(y), \tag{9}$$
   and hence $M(y) > 0$ is strictly increasing on $(0, \frac12]$.
2. For every $b \ge \frac12$ (passing to $b \downarrow \frac12$ by continuity since $\Xi(x \pm i/2) \neq 0$ for all $x \in \mathbb{R}$) and every $v \ge 0$,
   $$E(v) = 2\cosh(2bv)\,M(b) - 4v\int_0^b \sinh(2vy)\,M(y)\,dy + 2\int_0^b \cosh(2vy)\,Q_0(y)\,dy. \tag{10}$$
   In particular, at the strip edge $b = \frac12$, both interior terms are strictly negative:
   $$E(v) = 2\cosh(v)\,M\!\left(\tfrac12\right) - 4v\int_0^{1/2}\sinh(2vy)\,M(y)\,dy - 2\int_0^{1/2}\cosh(2vy)\,|Q_0(y)|\,dy. \tag{11}$$
3. *(Finite-prime boundary theorem.)* For every $b \ge \frac12$, let $A(z) := \frac12 s(s - 1)\pi^{-s/2}\Gamma(s/2)$ with $s = \frac12 - iz$, and let
   $$W_b(t) := \frac{1}{2\pi}\int_{\mathbb{R}} |G(x + ib)|^2\cos(xt)\,dx = \int_{|w| \le 1 - |t|/2} g\!\left(\tfrac{t}{2} + w\right) g\!\left(\tfrac{t}{2} - w\right)\cosh(2bw)\,dw,$$
   which vanishes identically for $|t| \ge 2$. Then $M(b) = M_{\mathrm{arch}}(b) + M_{\mathrm{prime}}(b)$, where $M_{\mathrm{arch}}(b)$ is (7) with $A$ in place of $\Xi$ and
   $$M_{\mathrm{prime}}(b) = -\sum_{n \in \{2, 3, 4, 5, 7\}} \frac{\Lambda(n)}{n^{1/2 + b}}\left(W_b(\log n) + \frac{\partial_b W_b(\log n)}{\log n}\right). \tag{12}$$

*Proof of Part 3.* For $b > \frac12$, $\sigma = \frac12 + b > 1$, so $\log|\zeta(\sigma - ix)| = \sum_{n \ge 2}\frac{\Lambda(n)}{n^\sigma\log n}\cos(x\log n)$ and $\partial_b\log|\zeta(\sigma - ix)| = -\sum_{n \ge 2}\frac{\Lambda(n)}{n^\sigma}\cos(x\log n)$ converge absolutely and uniformly in $x$. Termwise integration against the even functions $|G(x + ib)|^2$ and $\partial_b(|G(x + ib)|^2)$ produces $-\sum_{n \ge 2}\frac{\Lambda(n)}{n^{1/2 + b}}(W_b(\log n) + (\log n)^{-1}\partial_b W_b(\log n))$. Since $\operatorname{supp}(g) \subseteq [-1, 1]$, $\operatorname{supp}(W_b) \subseteq [-2, 2]$, so only integers $2 \le n \le e^2 = 7.389\dots$ with $\Lambda(n) \neq 0$ survive: $n \in \{2, 3, 4, 5, 7\}$. Continuity up to $b = \frac12$ follows because $G(z)$ has a simple zero at $z = i/2$ ($s = 1$), making $|G|^2\partial_y\log|A| = O(|z - i/2|)$ and $\partial_y(|G|^2)\log|A| = O(|z - i/2|\log|z - i/2|)$ continuous across $s = 1$. $\square$

### 3.3 Numerical verification of Theorem 23

The script [verify_green_orbit_energy.py](../scripts/verify_green_orbit_energy.py) independently verifies both (10) and (12) on the true $\Xi(z)$ and dyadic seed $G(z)$ at $b = 0.55$ (integrating $x \in [0, 220]$ and 12-point Gauss–Legendre quadrature on $y \in [0, 0.55]$, compared against the first 60 verified critical-line zeros where $E_{\mathrm{spec}} = 3.586835237$):

- **Finite-prime decomposition (12) at $b = 0.55$:**
  - $M(0.55) = 95.5285921279$ vs $M_{\mathrm{arch}}(0.55) + M_{\mathrm{prime}}(0.55) = 95.5285921151$ (`abs_err = 1.28e-08`, limited solely by the $x_{\max} = 220$ cutoff; at $n = 8$, $W_{0.55}(\log 8) = 7.8\times 10^{-11}$).
- **1D Green–Laplace identity (10) at $b = 0.55$:**

| $v$ | Boundary $2\cosh(2bv)M(b)$ | $-4v\int_0^b \sinh(2vy)M(y)\,dy$ | $+2\int_0^b \cosh(2vy)Q_0(y)\,dy$ | $E_{\mathrm{green}}(v)$ | Relative error vs $E_{\mathrm{spec}}$ |
|---:|---:|---:|---:|---:|---:|
| $0.0$ | $+191.057184$ | $0.000000$ | $-187.470348$ | $3.586835945$ | $1.98\times 10^{-7}$ |
| $1.0$ | $+318.782457$ | $-84.319163$ | $-230.876458$ | $3.586835958$ | $2.01\times 10^{-7}$ |
| $2.0$ | $+872.731703$ | $-472.681228$ | $-396.463639$ | $3.586836013$ | $2.17\times 10^{-7}$ |
| $4.0$ | $+7782.059648$ | $-5881.015600$ | $-1897.457211$ | $3.586836713$ | $4.12\times 10^{-7}$ |

### 3.4 First uncontrolled term on Route 1 and why the modular identity fails there

Identity (11) exposes the exact mechanism of the obstruction with zero ambiguity:

1. **What the modular-theta sign gives:** Dropping both strictly negative interior integrals yields $E(v) \le 2\cosh(v)M(\frac12) \sim M(\frac12)e^v$ ($\beta = \frac12$). Even retaining the $Q_0$-integral using the pointwise bound $\log|\Xi| \le -\log 2$ only subtracts $\sim \frac{|Q_0(1/2)|}{2v} e^v = O(v^{-1} e^v)$ as $v \to \infty$ (already visible in the table above: at $v = 4$, `term_M` carries $75.6\%$ of the cancellation while `term_Q0` carries $24.4\%$ and shrinks relative to the boundary as $O(1/v)$).
2. **Exact first uncontrolled term:** To beat $\beta = \frac12$ (even for a fixed $\beta < \frac12$), the interior $M$-integral
   $$-4v\int_{\beta}^{1/2}\sinh(2vy)\,M(y)\,dy$$
   must cancel $2\cosh(v)M(\frac12)$ down to $O(e^{2\beta v})$. By (9), $M(y) = M(\frac12) - \int_y^{1/2}|Q_0(t)|\,dt - \nu((y, \frac12])$. Hence obtaining an unconditional **lower bound** on $M(y)$ for $y \in (\beta, \frac12)$ that matches $M(\frac12) - \int_y^{1/2}|Q_0(t)|\,dt$ requires controlling $\partial_y\log|\Xi(x + iy)| = \operatorname{Re}\frac{\xi'}{\xi}(\frac12 + y - ix)$ inside the critical strip without crossing unknown zeros. By Theorem 23 Part 3, $M(\frac12)$ sees **only** the primes $p \le 7$; all primes $p \ge 11$ enter $E(v)$ strictly inside $0 < y < \frac12$, where the Euler product diverges.
3. **Explicit positive-kernel counterexample proving modular positivity alone cannot yield any $\beta < \frac12$:**
   For any parameter $a > 2\operatorname{arcosh}(2) \approx 2.633916$, define
   $$k_{\mathrm{mock}}(u) := c\left(e^{-u^2} + \frac14 e^{-(u - a)^2} + \frac14 e^{-(u + a)^2}\right) > 0, \qquad c := \frac{1}{2\sqrt{\pi}\,e^{1/16}\bigl(1 + \frac12\cosh(a/2)\bigr)} > 0.$$
   Its Fourier transform is
   $$\Xi_{\mathrm{mock}}(z) = \int_{\mathbb{R}} k_{\mathrm{mock}}(u)\,e^{-izu}\,du = c\sqrt{\pi}\,e^{-z^2/4}\!\left(1 + \frac12\cos(az)\right). \tag{13}$$
   Then $k_{\mathrm{mock}}$ is strictly positive, even, and super-exponentially decaying; $\Xi_{\mathrm{mock}}$ is entire, real and even on $\mathbb{R}$, normalized by $\Xi_{\mathrm{mock}}(\frac{i}{2}) = \frac12$, and satisfies the exact same closed-strip bound $|\Xi_{\mathrm{mock}}(x + iy)| \le \Xi_{\mathrm{mock}}(iy) \le \frac12$ ($\log|\Xi_{\mathrm{mock}}| \le -\log 2 < 0$ everywhere on $|y| \le \frac12$). Yet $\Xi_{\mathrm{mock}}$ vanishes at the off-line quartet
   $$z_{\mathrm{off}} = \pm\frac{\pi}{a} \pm i\,\beta_{\mathrm{mock}}(a), \qquad \beta_{\mathrm{mock}}(a) := \frac{\operatorname{arcosh}(2)}{a} \in \left(0, \frac12\right),$$
   where $|G(z_{\mathrm{off}})|^2 > 0$ (verified in [verify_green_orbit_energy.py](../scripts/verify_green_orbit_energy.py): at $a = 2.7$, $\beta_{\mathrm{mock}} = 0.487762$, $|\Xi_{\mathrm{mock}}(z_{\mathrm{off}})| = 1.54\times 10^{-16}$, $|G(z_{\mathrm{off}})|^2 = 2.786553 > 0$). Thus $E_{\mathrm{mock}}(v) \ge |G(z_{\mathrm{off}})|^2 e^{2\beta_{\mathrm{mock}}(a)v}$, and sending $a \downarrow 2\operatorname{arcosh}(2)$ drives $\beta_{\mathrm{mock}}(a) \uparrow \frac12$. No argument using only $k > 0$, evenness, rapid decay, and $|\Xi| \le \frac12$ on $|y| \le \frac12$ can ever force $E(v) \ll e^{2\beta v}$ for any fixed $\beta < \frac12$.

---

## 4. Route 2: Complete Joint Bilinear Audit of Log 43's Vaughan Type II Sum

Turning to the exact signed prime sum for the same dyadic seed, recall from [Log 41](41_single_seed_signed_prime_sum.md)–[Log 43](43_vaughan_prime_sum.md) that $T(x) = \sum_{n \ge 2}\Lambda(n)h(n/x) = \sqrt{x}\,S(\log x)$ where $h(y) = y^{-1/2}C(-\log y)$ is supported on $[e^{-2}, e^2]$, $\mathcal{M}h(s) := \int_0^\infty h(u) u^{s-1}\,du = \Phi(s - \frac12) = G(-i(s - \frac12))^2$ has a double zero at $s = 1$, and $T(x) \ll x^{1 - \delta}$ ($\delta = \frac12 - \beta > 0$) is equivalent to the zero-free strip $\operatorname{Re}\rho \le 1 - \delta$ ([Log 41, §1](41_single_seed_signed_prime_sum.md)).

By [Log 43, Lemma 1](43_vaughan_prime_sum.md), for either scale $q(x) = x^\theta$ ($0 < \theta < 1$, e.g. balanced $\theta = \frac23$) or $q(x) = \exp((\log x)^{2/3})$, with $D = x/q$ and any fixed $\frac12 < a < 1$ and $B > 0$,
$$T(x) = \sum_{q^a < m \le e^2 q}\Lambda(m)\sum_{r > D} b_D(r)\,h\!\left(\frac{mr}{x}\right) + O_{a, B}(x^{-B}), \qquad b_D = \epsilon - \mathbf{1} * \mu_{\le D}. \tag{14}$$
[Log 43](43_vaughan_prime_sum.md) only audited the row-wise one-sided majorant $E_\sigma(x) = \sum_{D < r < 2D}[\sigma\mu(r)T(x/r)]_+$. Here we audit **both** joint bilinear Cauchy–Schwarz orders on (14).

### 4.1 Order 2: Cauchy–Schwarz in $r$ (preserving full inner prime cancellation)

On the surviving band $D < r < 2D$, $b_D(r) = \mu(r)$ and every contributing $m$ satisfies $m \ge e^{-2}q/2 > q^a$ for large $x$, so the inner sum over $m$ is exactly $T(x/r)$. Applying Cauchy–Schwarz in $r$ gives the majorant
$$\mathcal{C}_2(x) := \left(\sum_{D < r < 2D}\mu(r)^2\right)^{1/2}\left(\sum_{D < r < 2D}\left|T\!\left(\frac{x}{r}\right)\right|^2\right)^{1/2}.$$
By Cauchy–Schwarz in the reverse direction, $\mathcal{C}_2(x) \ge \sum_{D < r < 2D}|\mu(r)T(x/r)| = E_+(x) + E_-(x) \ge \max(E_+(x), E_-(x))$ pointwise for every $x > e^2$. Therefore [Log 43, Lemma 2 and eq. (5)](43_vaughan_prime_sum.md) apply directly to $\mathcal{C}_2(x)$:
- For $q = \exp((\log x)^{2/3})$: $\mathcal{C}_2(x) \ge c\,x/\sqrt{q(x)}$ infinitely often, ruling out every fixed power saving $\delta > 0$.
- For any power scale $q = x^\theta$ ($0 < \theta < 1$): $\mathcal{C}_2(x) \ge c\,x^{1 - \theta/2}$ infinitely often (from the verified first critical-line zero $\gamma_1 \approx 14.1347$), and $\mathcal{C}_2(x) \ll x^{1 - \delta} = x q^{-\delta/\theta}$ forces absolute Mellin convergence of $T$ on $\operatorname{Re} w > 1 - \delta/\theta$, i.e. the **strictly wider** zero-free strip $\operatorname{Re}\rho \le 1 - \delta/\theta < 1 - \delta$ (at balanced $\theta = \frac23$, $\operatorname{Re}\rho \le 1 - \frac{3\delta}{2}$ and $\delta \le \frac13$).

### 4.2 Order 1: Cauchy–Schwarz in $m$ (preserving full $b_D(r)$ cancellation)

Set $\mathcal{J}_D(y) := \sum_{r > D} b_D(r) h(r/y)$. Fix a dyadic scale $M \in [q^a/2, 2e^2 q]$ and a smooth bump $\psi \in C_c^\infty((\frac12, 4))$ with $\psi \ge 1$ on $[1, 2]$ built from the same dyadic box convolution as $\phi$ so that $\|\psi^{(K)}\|_\infty \le \exp(C_0(K+1)^2)$. Applying Cauchy–Schwarz in $m$ to the dyadic block $M < m \le 2M$ of (14) yields the majorant
$$\mathcal{C}_1(x; M, D) := \left(\sum_{M < m \le 2M}\Lambda(m)^2\right)^{1/2} \mathcal{S}_1(x; M, D)^{1/2}, \qquad \mathcal{S}_1(x; M, D) := \sum_{m \ge 1}\psi\!\left(\frac{m}{M}\right)\left|\mathcal{J}_D\!\left(\frac{x}{m}\right)\right|^2. \tag{15}$$

**Theorem 24 (Exact Order-1 Cauchy–Schwarz obstruction on the Vaughan Type II sum).**
Let $q(x) = x^\theta$ ($0 < \theta < 1$) or $q(x) = \exp((\log x)^{2/3})$, $D = x/q(x)$, and $\frac12 < a < 1$.
1. *(Zero-frequency exactness.)* For every $B > 0$ and every $M \in [q^a/2, 2e^2 q]$, all nonzero Poisson frequencies in $m$ are negligible pointwise:
   $$\mathcal{S}_1(x; M, D) = \int_0^\infty \psi\!\left(\frac{u}{M}\right)\left|\mathcal{J}_D\!\left(\frac{x}{u}\right)\right|^2 du + O_{a, B}(x^{-B}). \tag{16}$$
2. *(Exact Mellin identity and unconditional lower bound.)* For every fixed zero $\rho = \beta_0 + i\gamma_0$ of $\zeta(s)$ with $\beta_0 < 1$ and $\mathcal{M}h(\rho) \neq 0$ (which holds for every off-line zero and for the verified first critical-line zero $\rho_1 = \frac12 + i\gamma_1$), there is a constant $c_{\rho, a} > 0$ such that for **all sufficiently large $x$**,
   $$\max_{q^a/2 \le M \le 2e^2 q} \mathcal{C}_1(x; M, D) \;\ge\; c_{\rho, a}\,|\mathcal{M}h(\rho)|\,\sqrt{\log q}\;x^{\beta_0}\,q^{a(1 - \beta_0)}. \tag{17}$$

*Proof.*
1. Put $F_{x, M}(t) := \psi(t)|\mathcal{J}_D(x/(Mt))|^2$, supported on $t \in [\frac12, 4]$. By Poisson summation,
   $$\mathcal{S}_1(x; M, D) = M\int_0^\infty F_{x, M}(t)\,dt + M\sum_{k \neq 0}\widehat{F}_{x, M}(kM).$$
   On $t \in [\frac12, 4]$, $h(\frac{Mr}{x}t) \neq 0$ forces $\frac{Mr}{x} \in [\frac14 e^{-2}, 2e^2]$, so every $t$-derivative differentiates $h$ at a bounded scale $w = Mr/x \le 2e^2$. Using the dyadic derivative bound $\|h^{(K)}\|_\infty \le \exp(C(K+1)^2)$ ([Log 43, Lemma 1](43_vaughan_prime_sum.md)) and $\sum_{r \le 2e^2 x/M}|b_D(r)| \le \sum_{r \le 2e^2 x/M}\tau(r) \ll \frac{x\log x}{M}$, the Leibniz rule gives $\|F_{x, M}^{(K)}\|_1 \ll (x\log x/M)^2 \exp(C'(K+1)^2)$. Integrating by parts $K$ times gives
   $$|\widehat{F}_{x, M}(kM)| \ll \left(\frac{x\log x}{M}\right)^2 |k|^{-K}\exp\!\bigl(C'(K+1)^2 - K\log M\bigr).$$
   Taking $K = \lfloor \frac{\log M}{2C'}\rfloor$ makes the exponential $\le \exp(-(\log M)^2/(4C'))$, which is $O_{a, B}(x^{-B})$ for both choices of $q$ since $(\log M)^2 / \log x \ge a^2(\log q)^2/\log x \to \infty$. Summing $|k|^{-K}$ over $k \neq 0$ proves (16).

2. Because $b_D(1) = \epsilon(1) - \mu(1) = 0$ and $b_D(r) = -\sum_{d \mid r}\mu(d) = 0$ for $2 \le r \le D$, we have $b_D(r) = 0$ for **all** $1 \le r \le D$. Hence $\mathcal{J}_D(y) = \sum_{r \ge 1} b_D(r) h(r/y)$ vanishes identically for $0 < y \le e^{-2}D$. Moreover, for $y \ge D q^{1 - a}$, writing $\mathcal{J}_D(y) = -\sum_{d \le D}\mu(d)\sum_{\ell \ge 1} h(d\ell/y)$ with $y/d \ge y/D \ge q^{1 - a}$ and applying the Poisson bound of [Log 43, Lemma 1](43_vaughan_prime_sum.md) yields $|\mathcal{J}_D(y)| \ll_{a, B} D(y/D)^{-B}$ for every $B > 0$. Thus $\mathcal{J}_D$ is smooth, supported on $[e^{-2}D, \infty)$, and rapidly decaying as $y \to \infty$, so its Mellin transform is entire and equals (by analytic continuation from $\operatorname{Re} s > 1$)
   $$\int_{e^{-2} D}^\infty \mathcal{J}_D(y)\,y^{-s - 1}\,dy = \bigl(1 - M_D(s)\zeta(s)\bigr)\,\mathcal{M}h(s), \qquad M_D(s) := \sum_{d \le D}\mu(d)d^{-s}. \tag{18}$$
   Evaluating (18) at a zero $s = \rho = \beta_0 + i\gamma_0$ of $\zeta(s)$ (where $1 - M_D(\rho)\zeta(\rho) = 1$) and discarding the super-polynomially negligible tail $y \ge D q^{1 - a}$ gives
   $$\mathcal{M}h(\rho) = \int_{e^{-2} D}^{D q^{1 - a}} \mathcal{J}_D(y)\,y^{-\rho - 1}\,dy + O_{a, B}(x^{-B}).$$
   Cover $[e^{-2}D, D q^{1 - a}]$ by dyadic intervals $I_j = [R_j, 2R_j]$ ($M_j = x/(2R_j) \in [q^a/2, 2e^2 q]$). By (16) and the change of variable $y = x/u$, since $\psi \ge 1$ on $[1, 2]$ and $\sum_{M_j < m \le 2M_j}\Lambda(m)^2 \asymp M_j\log M_j$,
   $$\mathcal{C}_1(x; M_j, D)^2 \ge c_1 M_j (\log M_j)\,x\int_{R_j}^{2R_j} |\mathcal{J}_D(y)|^2\frac{dy}{y^2} - O_{a, B}(x^{-B}) \ge c_2 x^2(\log q)\int_{R_j}^{2R_j} |\mathcal{J}_D(y)|^2\frac{dy}{y^3} - O_{a, B}(x^{-B}).$$
   Applying Cauchy–Schwarz on each $I_j$ and summing the geometric series over $R_j \le D q^{1 - a}$ (using $1 - \beta_0 > 0$),
   $$|\mathcal{M}h(\rho)| - O_{a, B}(x^{-B}) \le \sum_j \left(\int_{R_j}^{2R_j}|\mathcal{J}_D(y)|^2\frac{dy}{y^3}\right)^{1/2}\left(\int_{R_j}^{2R_j} y^{1 - 2\beta_0}\,dy\right)^{1/2} \ll_{\beta_0} \frac{(D q^{1 - a})^{1 - \beta_0}}{x\sqrt{\log q}}\max_j \mathcal{C}_1(x; M_j, D).$$
   Since $D q^{1 - a} = x/q^a$, solving for $\max_j \mathcal{C}_1(x; M_j, D)$ yields (17). $\square$

### 4.3 Consequences of Theorem 24 (exact first uncontrolled term on Route 2)

- **Power cutoffs $q = x^\theta$ ($0 < \theta < 1$, including balanced $\theta = \frac23$):**
  1. Plugging the verified first critical-line zero ($\beta_0 = \frac12$, $|\mathcal{M}h(\rho_1)| = |G(\gamma_1)|^2 \approx 1.0103$) into (17) gives $\max_M \mathcal{C}_1(x; M, D) \gg \sqrt{\log x}\,x^{(1 + a\theta)/2}$ for **all** large $x$. At balanced cutoffs $\theta = \frac23$ and any $a \in (\frac12, 1)$, this exceeds $x^{2/3}\sqrt{\log x}$, so Order 1 cannot even reach $\delta = \frac13$ under RH.
  2. Achieving $\max_M \mathcal{C}_1(x; M, D) \ll x^{1 - \delta}$ forces $\beta_0 + a\theta(1 - \beta_0) \le 1 - \delta$, i.e. the **strictly wider** zero-free strip
     $$\operatorname{Re}\rho \le 1 - \frac{\delta}{1 - a\theta} < 1 - \delta \qquad \left(\text{at }\theta = \tfrac23,\; a > \tfrac12:\; 1 - \frac{\delta}{1 - 2a/3} < 1 - \frac{3\delta}{2}\right).$$
- **Subpower cutoff $q = \exp((\log x)^{2/3})$:** Achieving $\max_M \mathcal{C}_1(x; M, D) \ll x^{1 - \delta}$ forces $\beta_0 \le 1 - \delta$ (circular zero exclusion). By (18) and Mellin–Plancherel, controlling the zero frequency $\int_{e^{-2}D}^\infty |\mathcal{J}_D(y)|^2 y^{-2\sigma - 1}\,dy$ is directly equivalent to $L^2$-mollification of $1 - M_D(s)\zeta(s)$ on $\operatorname{Re} s = \sigma = 1 - \delta$ — the exact same Hardy-space obstruction found in [Log 45, eq. (10)](45_coupled_theta_form.md).
- **Exact first uncontrolled term on Route 2:** In the Type II sum (14), there is no oscillatory exponential phase $e(\alpha mr)$ to kill the off-diagonal $r_1 \neq r_2$ in the $k = 0$ Poisson frequency of $\mathcal{S}_1$. Any single-variable Cauchy–Schwarz bound discards either $r$-cancellation (Order 2, measuring $T(x/r)$ at smaller scale $q$) or $m$-cancellation (Order 1, measuring the mollified Möbius sum $\mathcal{J}_D(y)$ with Mellin transform $(1 - M_D\zeta)\mathcal{M}h$). Controlling (14) unconditionally therefore requires **simultaneous bilinear cancellation in both $\Lambda(m)$ and $b_D(r)$** without decoupling via single-variable Cauchy–Schwarz.

---

## 5. Failure-Mode Audit

| Failure mode | Route 1 (Planar Green–Laplace) | Route 2 (Vaughan Type II bilinear) |
|---|---|---|
| **1. Wrong pairing** | Avoided: $E(v) = \|U_v Jg\|_{\mathcal{H}}^2$ is the exact positive ambient norm of Theorem 22, directly equivalent to zero exclusion via Proposition 1. | Avoided: $T(x) = \sqrt{x} S(\log x)$ is the exact signed prime correlation of the dyadic seed ([Log 41](41_single_seed_signed_prime_sum.md)). |
| **2. Circular zero exclusion** | **Primary wall:** Controlling the interior $M$-integral $-4v\int_\beta^{1/2}\sinh(2vy)M(y)\,dy$ requires continuing $\operatorname{Re}(\xi'/\xi)(\frac12 + y - ix)$ into $y \in (\beta, \frac12)$ without crossing zeros. | **Primary wall:** Both Order 2 ($\operatorname{Re}\rho \le 1 - \delta/\theta$) and Order 1 ($\operatorname{Re}\rho \le 1 - \delta/(1 - a\theta)$ for $q = x^\theta$, or $\operatorname{Re}\rho \le 1 - \delta$ for subpower $q$) require a zero-free strip at least as wide as—and for power scales strictly wider than—the target strip. |
| **3. Suppressing detecting tests** | Avoided: $G(z)$ is fixed and nonzero at every off-line node; verified by $k_{\mathrm{mock}}$ where $|G(z_{\mathrm{off}})|^2 > 0$. | Avoided: $\mathcal{M}h(\rho) = G(\bar z_\rho)^2 \neq 0$ at every off-line zero and at $\gamma_1 \approx 14.1347$. |
| **4. Losing sign at intermediate step** | Avoided at $y = \frac12$ (where $k > 0$ gives an exact sign $\log|\Xi| \le -\log 2$), but **encountered in the interior**: dropping $-4v\int_0^{1/2}\sinh(2vy)M(y)\,dy$ loses the exact cancellation against $2\cosh(v)M(\frac12)$ needed to beat $\beta = \frac12$. | **Encountered in both CS orders:** Taking absolute values after summing one variable destroys cross-cancellation in the other variable ($r$ in Order 2; $m$ in Order 1, leaving the nonnegative $k = 0$ square $|\mathcal{J}_D(y)|^2$). |

---

## 6. Bottom Line for the Global Operator

- The unconditional Krein-space dilation generator $D_{\mathcal{K}}$ of Theorem 22 ([Log 48](48_audit_of_logs_39_to_47_and_krein_operator_verdict.md)) stands unchanged.
- Neither the regularized planar theta identity (Route 1) nor joint single-variable Cauchy–Schwarz on Vaughan's Type II decomposition (Route 2) yields $E(v) \ll_\varepsilon e^{2\varepsilon v}$ or even $E(v) \ll e^{2\beta v}$ for any fixed $\beta < \frac12$.
- Any future arithmetic estimate that breaks $\beta = \frac12$ on this single-seed target must either (a) use a **non-positivity arithmetic property of $\Xi$** beyond $k > 0$ and $|\Xi| \le \frac12$ (ruling out $k_{\mathrm{mock}}$ of (13)) to lower-bound $M(y)$ inside $y \in (\beta, \frac12)$, or (b) exploit **simultaneous cancellation in both $\Lambda(m)$ and $b_D(r)$** in (14) without separating the two variables by Cauchy–Schwarz.
