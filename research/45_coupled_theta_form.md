# A coupled arithmetic form that passes the theta test

**Verdict.** The construction below reproduces the full mixed Weil form. The cutoff theta tests tend to zero in its positive ambient Hilbert norm, in both parities, and the test space detects every zero. I proved positivity for all linear combinations of two imaginary-axis resolvent probes and a quantitative lower bound on the entire test space. Global positivity remains open. A prime-product approximation intended to prove it fails even after correcting for the pole at one.

## Construct the form before taking a sign

Use $D_0=-\partial_u^2+1/4$, $\mathcal D_0=D_0 C_c^\infty(\mathbb R;\mathbb C)$ and $F(z)=\int f(u)e^{-izu}du$. Let $k$ be the even arithmetic theta kernel of Log 41, normalized by $\widehat k(z)=\Xi(z)=\xi(1/2+iz)$. One can construct the following positive planar measure directly from this single theta transform, without specifying the locations of any zeros:

$$
d\mu_\varepsilon(z)=
\frac{\varepsilon^2|\Xi'(z)|^2}{\pi(|\Xi(z)|^2+\varepsilon^2)^2}\,dA(z),
\qquad
\mu=\lim_{\varepsilon\downarrow0}\mu_\varepsilon
=\frac1{2\pi}\Delta\log|\Xi| . \tag{1}
$$

The limit is local weak convergence. The density comes from applying $(2\pi)^{-1}\Delta$ to $\tfrac12\log(|\Xi|^2+\varepsilon^2)$. These potentials converge in local $L^1$ by factoring $\Xi$ at each zero. Since $\Delta\log|z|=2\pi\delta_0$, the resulting measure gives mass $m_\rho$ to $z_\rho=(\rho-1/2)/i$. It is symmetric under $z\mapsto\bar z$ by the functional equation and reality of $\Xi$ on the real axis. The gamma and Euler factors are combined in $\Xi$ before this measure is formed. [Arithmetic theta transform, Log 41](41_single_seed_signed_prime_sum.md)

Define $Jf=F$ in $L^2(\mu)$ and let $\mathcal R v(z)=v(\bar z)$. The coupled form is

$$
\mathcal B(f,g)=\langle Jf,\mathcal R Jg\rangle
=\int F(z)\overline{G(\bar z)}\,d\mu(z). \tag{2}
$$

For every prescribed finite family of tests, first integrate against (1) with a compact, reflection-symmetric cutoff, take $\varepsilon\downarrow0$, then exhaust the plane. Both the ambient and reflected pairings converge entrywise in this order. For the exhaustion use rapid Fourier decay on $|\Im z|\le1/2$ and $N(T)=O(T\log T)$. The resulting mixed sum is exactly the explicit formula. In particular, for $C_{fg}=f*\widetilde g$ and $f,g\in\mathcal D_0$ it gives

$$
\mathcal B(f,g)=
\int_{\mathbb R}\big[\Re\psi(1/4+it/2)-\log\pi\big]F(t)\overline{G(t)}\,\frac{dt}{2\pi}
-\sum_{n\ge2}\frac{\Lambda(n)}{\sqrt n}
       \big[C_{fg}(\log n)+C_{fg}(-\log n)\big]. \tag{3}
$$

Indeed $F(z)\overline{G(\bar z)}$ is the entire transform of $C_{fg}$. Applying the explicit formula to this product gives both prime lags with the displayed minus sign. The two pole values vanish by $D_0$. The prime sum is finite by support. Thus (2) recovers cross terms for different, possibly complex, tests. Under simultaneous translation the two factors acquire reciprocal phases $e^{-ivz}$ and $e^{ivz}$, so $\mathcal B$ is translation invariant. In the positive ambient norm the same translations are bounded by $e^{|v|/2}$. [Mixed explicit formula, Log 39, equation (1)](39_global_operator_audit.md)

## Check the theta family and detection

Let $g_R=D_0(\chi_R k)$ with the even cutoff of Log 44, and include the odd family $\partial_u g_R$. The Fourier limit of $g_R$ is $(z^2+1/4)\Xi(z)$. It vanishes at **all** the nodes supporting $\mu$. On their strip the Fourier error is $O_{N,c}((1+|z|)^{-N}e^{-c e^{2R}})$ for each $c<\pi$, $c>0$, by the theta tails and integration by parts. Multiplication by $iz$ gives the same conclusion for the odd tests. In particular,

$$
\|Jg_R\|+\|J\partial_u g_R\|=O_c(e^{-c e^{2R}}). \tag{4}
$$

This is a norm estimate before reflection, so every mixed pairing with a fixed ambient vector also vanishes. It holds under any fixed translation. To check detection, at any prescribed node $z_0$ of multiplicity $m$ use the deflated transform $\Xi(z)/(z-z_0)^m$. The cutoff and $D_0$ construction in Log 44, divided by $(z_0^2+1/4)\Xi^{(m)}(z_0)/m!$, yields compact tests whose images tend in $L^2(\mu)$ to the indicator of that node. Finite sequences are dense. Thus the test space in (2) sees all nodes, including both members of any hypothetical nonreal pair. [Theta estimates and deflation, Log 44](44_joint_prime_pairs_and_theta_tests.md)

## What positivity the construction gives

The reflection in (2) is essential. On the full test space one has the exact identity

$$
\|Jf\|^2-\mathcal B(f,f)
=\tfrac12\int |F(z)-F(\bar z)|^2\,d\mu(z). \tag{5}
$$

There is an unconditional mixed positivity result in this same completion. For $y>0$ use the vector $v_y(z)=1/(z-iy)$, which lies in $L^2(\mu)$ by the zero count. Put $H=-\Xi'/\Xi$ and $H(iy)=i d(y)$. The paired Hadamard product of the even order-one function $\Xi$ gives

$$
\langle v_y,\mathcal R v_v\rangle
=\frac{H(iy)-\overline{H(iv)}}{iy+iv}
=\frac{d(y)+d(v)}{y+v}.
$$

The difference of the two log derivatives is absolutely summable term by term. For clarity, pair zeros $\pm z$ in the product. Their contribution to $d(y)$ is $2m y/(y^2+z^2)$, and conjugate pairs are combined by taking real parts. All zeros have $|\Im z|<1/2$ and $|\Re z|>14$ by the known low-zero verification. Thus $W=z^2$ has $|\arg W|<\pi/4$. For $s>0$ the real part of $1/(s+W)$ is positive and strictly decreasing, and the real part of $s/(s+W)$ is strictly increasing. The derivative tests follow from $\Re(s+W)^{-2}>0$ and $\Re[W/(s+W)^2]>0$. Summing proves that $d(y)/y$ decreases and $y d(y)$ increases. For $y>v$, this gives $v/y<d(y)/d(v)<y/v$. Substitution into the two-by-two determinant proves strict positivity on $\operatorname{span}\{v_y,v_v\}$. [Low-zero input used in Log 41](41_single_seed_signed_prime_sum.md)

The same mixed kernel has a real-variable formula containing only the arithmetic theta function. For a node $z$ set $b_u(z)=\int_u^\infty k(t)e^{iz(t-u)}dt$. The vanishing of $\Xi(-z)$ allows the opposite tail at $u<0$. Integration by parts in the appropriate tail gives $|b_u(z)|\ll_c(1+|z|)^{-1}e^{-c e^{2|u|}}$ for $0<c<\pi$. Then, for all real $u,v$,

$$
\langle b_u,\mathcal R b_v\rangle=L(u,v)
=2\int_{|u+v|/2}^{\infty}
 t\,k\!\left(t+\frac{u-v}{2}\right)k\!\left(t-\frac{u-v}{2}\right)\,dt .
$$

To check the mixed identity, put $M(y)=\Xi(iy)=\int e^{-yu}k(u)du$. Since $\partial_u b_u=-izb_u-k(u)$, the bilateral Laplace transform of $b_u$ at $y>0$ is $iM(y)v_y$. The double Laplace transform of its reflected pairing at $y,w>0$ is thus $[M'(y)M(w)+M(y)M'(w)]/(y+w)$. For the displayed integral, evenness of $k$ also writes $L(u,v)$ as $\int_0^\infty(2s-u-v)k(u-s)k(v-s)ds$. Fubini gives the very same double transform, proving the identity by uniqueness. The $b_u$ span a dense subspace because their Laplace integrals contain all the resolvent probes.

This gives a direct positivity test on the actual arithmetic kernel. Since $k>0$, $L(u,v)>0$ pointwise. For $u,v>0$ another expression for $L$ has integrand $(2s+u+v)k(s+u)k(s+v)$ over $s\ge0$. For two distinct parameters $u,v$, the determinant of this integrand's two-by-two matrix at fixed $s$ equals
$-(u-v)^2 k(s+u)^2k(s+v)^2<0$. Thus assigning an independent positive square to each $s$ is impossible. The sign on arbitrary mixed tests depends on integration across $s$.

The span of probes over all $y>0$ is dense: orthogonality to all of them makes the corresponding Cauchy transform vanish on the positive imaginary axis. Cauchy–Schwarz and the zero count give locally normal meromorphic convergence off the nodes, so the residues force every coordinate of the orthogonal vector to vanish. Positivity on two probes does not settle the sign on this span. A single hypothetical quartet of distinct nonreal nodes has two positive and two negative directions for reflection. Its two-probe form is strictly positive by the same calculation. Three distinct Cauchy probes are independent on the quartet, since a rational function with those three simple poles has numerator of degree at most two and cannot vanish at four distinct nodes unless it is zero. After projecting the third vector off the positive plane in the reflected form, the remaining vector has strictly negative square. Thus a proof adding the quartet contributions as positive matrices already fails at the third probe. Positivity of the total would need information that couples different zeros.

## Try to control the reflection by the arithmetic of zeta

There is a global estimate for the right side of (5). Write

$$
L_\zeta=\sum_{\Re\rho>1/2}m_\rho\log\left|\frac{\rho}{1-\rho}\right|,
\qquad N(f)=\sup_{t\in\mathbb R,\,|v|\le1/2}\sqrt{1+t^2}\,|F'(t+iv)|.
$$

If $\rho=1/2+\eta+i\gamma$, $0<\eta<1/2$, its reflection-pair contribution in (5) is at most $4m_\rho\eta^2 N(f)^2/(1+\gamma^2)$. Also
$\log|\rho/(1-\rho)|\ge\eta/(1+\gamma^2)$ by applying $\log(1+b)\ge b/(1+b)$ to the ratio of squared moduli. Hence

$$
0\le\|Jf\|^2-\mathcal B(f,f)\le 2L_\zeta N(f)^2 . \tag{6}
$$

The Balazard–Saias–Yor identity gives $L_\zeta=\int\log|\zeta(s)|\,dP$ on $s=1/2+it$, with $dP=dt/(2\pi|s|^2)$, a probability measure. It is harmonic measure from $s=1$. Put $b(s)=(s-1)/s$, so $b\zeta$ is analytic at $1$ with value one and $|b|=1$ on the boundary. For a Dirichlet polynomial $A(s)=\sum a_n n^{-s}$ with $A(1)=1$, Jensen's inequality for $\log|A|$ gives $\int\log|A|\,dP\ge0$. Concavity of the logarithm then gives

$$
2L_\zeta\le\log I(A),\qquad
I(A)=\int|\zeta(s)A(s)|^2\,dP
=\int_0^\infty\left|\sum_n a_n\{u/n\}\right|^2\frac{du}{u^2}. \tag{7}
$$

The last equality is Mellin–Plancherel applied to $-\zeta(s)/s=\int_0^\infty\{u\}u^{-s-1}du$ on $0<\Re s<1$. [Balazard, Saias and Yor, *Notes sur la fonction ζ de Riemann, 2*](https://translations.thosgood.net/AIM-143-1999-284.html)

An actual arithmetic multiplier improves (6). Write $C=\log(2\pi)-\gamma_{\rm E}=\int_0^\infty\{u\}^2du/u^2$. The evaluation follows by integrating separately on $[j,j+1]$ and using Stirling's formula. Set $A(s)=1+a(2^{-s}-1/2)$ with $a$ real. The difference $\{u/2\}-\{u\}/2$ equals half the indicator that $\lfloor u\rfloor$ is odd, so its squared norm with measure $du/u^2$ is $(\log2)/4$. Since $\|\{u/2\}\|^2=C/2$, its inner product with $\{u\}$ is $(C-\log2)/4$. Minimizing this exact quadratic gives

$$
\mathcal B(f,f)\ge\|Jf\|^2-(\log C_*)N(f)^2,\qquad
C_*=C-\frac{(C-\log2)^2}{4\log2}. \tag{8}
$$

This controls a loss for every fixed test. The theta family shows exactly why a small positive coefficient in (8) does not settle the sign. There is a real $t_0$ with $F_\infty'(t_0)\ne0$, since $F_\infty$ is nonconstant. Differentiating the cutoff transforms at $t_0$ converges to this value by dominated convergence against $|u|$ times the theta tails. Thus $\liminf_R N(g_R)>0$ while $\|Jg_R\|\to0$. No uniform bound $N(f)\le C'\|Jf\|$ can repair (8), even though the form itself passes the theta test.

**Can arithmetic multipliers drive the loss in (7) to zero?** For *any* finite Dirichlet polynomial with $A(1)=1$, the function inside the norm in (7) equals $u$ on $0<u<1$ and $u-a_1$ on $1<u<2$. Optimizing over even complex $a_1$ therefore gives

$$
I(A)\ge 1+\min_c\int_1^2 |u-c|^2\,du/u^2
=2-2(\log2)^2>1. \tag{9}
$$

This is a lower bound on the proposed **upper estimate** for the defect. It supplies no lower bound on $L_\zeta$.

A pole correction removes the obstruction on $(1,2)$. Allow $A(s)=sB(s)/(s-1)$ where $B(s)=\sum b_n n^{-s}$ has $B(1)=0$ and $B'(1)=1$. This $A$ is bounded and analytic in the half-plane, with $A(1)=1$, and $b\zeta A=\zeta B$. The boundary norm is now exactly

$$
\int|\zeta B|^2dP
=1+\int_1^\infty \left|1-\sum_n b_n\lfloor u/n\rfloor\right|^2\,du/u^2 . \tag{10}
$$

Indeed use the same fractional-part transform, $\sum b_n/n=0$, and $1/s$ as the Mellin transform of $\mathbf1_{u\ge1}$. The cross term in $\|\zeta B-1\|^2$ uses $(\zeta B)(1)=1$, its Hardy-space mean value. For justification, $b\zeta$ belongs to disk $H^2$ in the coordinate $b(s)$: after division by $s$ its half-plane transform is $1/s-b(s)\int_1^\infty\{u\}u^{-s-1}du$, a sum of half-plane $H^2$ functions. Multiplication by the bounded $A$ preserves this property. Taking $b_1=1$ now matches the first interval exactly.

Test this repair with the actual Euler product. Put $D_y(s)=\prod_{p\le y}(1-p^{-s})$, $\alpha=D_y(1)$, $L_y=\sum_{p\le y}\log p/(p-1)$ and choose
$B_y=(D_y-\alpha)/(\alpha L_y)$. It has both required normalizations. Inclusion–exclusion gives

$$
\sum_n b_n\lfloor u/n\rfloor
=\frac{\#\{j\le u:(j,\prod_{p\le y}p)=1\}-\alpha\lfloor u\rfloor}
       {\alpha L_y}.
$$

For $y/2\le u\le y$ the count is one. Here $\alpha y\to\infty$ (already the product over 2 and all odd integers up to $y$ gives $\alpha\gg y^{-1/2}$), and partial summation of Chebyshev's bound gives $L_y\ll\log y$. The integral error in (10) is consequently $\gg y/(\log y)^2$. This candidate diverges at a growing arithmetic scale even after correcting the pole.

What remains for this positivity proof is a bound driving the error in (10) to zero with different coefficients, or an estimate that controls the reflected part of (5) directly on all tests. If an interior zero exists, Hardy-space evaluation at that zero already prevents norm convergence of $\zeta B$ to one. Such convergence cannot be imported as an unconditional approximation theorem. The coupled form, its mixed terms, and its vanishing theta norms have been established independently of this missing step. The global self-adjoint dilation generator has not been obtained.
