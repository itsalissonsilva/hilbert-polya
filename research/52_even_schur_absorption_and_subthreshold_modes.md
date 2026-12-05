# Sharp absorption at the even Schur complement and the equation below one

**Verdict.** At each fixed sufficiently large $R$, the even Schur minimizing graph contains explicit profiles on which the signed remainder cancels asymptotically the entire positive comparison. This proves sharpness of the proposed absorption constant from below. Whether the constant exceeds one remains open. A quantitative synthesis bound for prescribed probes reaches the required exponential scale with an uncontrolled constant. On the prime side, any subthreshold eigenfunction would have an oscillatory, non-tempered centered output. A fixed smoothing of its translation correlation must grow past both signs of $e^{\beta t}$ for some $\beta>0$. The null identity and the moment constraints admit explicit nonzero prime-generated solutions, leaving the self-consistent eigenvalue equation as the additional condition.

## 1. The absorption constant at one fixed R

Use $a=\pi/4$, $t_r=a-e^{-r}$, $d_r^2=L(it_r,-it_r)$ and Log 51's even operators on $L^2(R,\infty)$. Write $G=H+D+E$ for the exact form, the horizontal Gram, the vertical Gram and the signed remainder. Let $P$ be Log 47's high-energy projection, $X=\operatorname{ran}P$, $Y=X^\perp$, $T_Gy=y-(PG|_X)^{-1}PGy$. Fix $R$ large enough that the high block is coercive. Write $C[z]=\langle Cz,z\rangle$. The desired inequality is $-E[z]\le H[z]+D[z]$ for $z\in T_GY$. [The two Grams and the minimizing lift](51_prime_side_theta_schur_complement.md)

Here is the signed comparison before taking any estimates. Write $h_0$ for the zero extension of $h(t)=k(it)$ from $(-a,a)$. At lag $l>0$ put $U_t(l)=h_0(t-l)$ and $A_t(l)=h_0(t+l)$. In a finite combination, write $U,A$ for their sums with the same complex coefficients (including $1/d_r$), and $U_1,A_1$ for the sums with each coefficient multiplied by $t$. Log 51's boundary identities give

$$
(D+E)[f]=\int_0^\infty l(|U|^2-|A|^2)\,dl
 +\Re\int_0^\infty(U_1\overline A-U\overline{A_1}-2A_1\overline A)\,dl .
$$

In fact $B(t,v)=(t-v)\int_0^\infty(U_t A_v-A_t U_v)dl/2$, by subtracting integrals starting at $v$ and $t$ in the common boundary variable. The exact tail removed from $D(t,v)$ to obtain $B(t,-v)$ is $\int_0^\infty(t+v+l)A_t(l)A_v(l)dl$ by evenness and the substitution $s=t+v+l$. This proves the displayed identity by polarization. It also holds for $L^2$ profiles by continuity, since the four synthesis kernels here have uniformly bounded support and amplitude before multiplication by $d_r^{-1}\in L^2$. The packet test below keeps all these mixed terms.

**Fixed-$R$ synthesis theorem.** There are actual profiles $z_n\in T_GY$, and a constant $C_R$, such that

$$
D[z_n]=1,\qquad
H[z_n]+|G[z_n]|\le \left(\frac{C_R^n}{n!}\right)^2,\qquad
\|z_n\|_2\le C_R^n. \tag{1}
$$

In particular $-E[z_n]/(H[z_n]+D[z_n])\to1$. This is an estimate relative to the two Gram energies on the minimizing graph. It leaves the sign of $G[z_n]$ undetermined.

**The vertical feature.** Write $h(t)=k(it)$, $h_0$ for its zero extension from $(-a,a)$, and $V_t(s)=\sqrt{s}\,h_0(t-s)$ for $s>0$. The first pair of shifted-lattice terms at the odd cusp gives, with $\nu=\pi/8$,

$$
h(-a+y)\sim-\frac{\nu^2}{\sqrt2}\,y^{-9/2}\exp(-\nu/y),
\qquad y\downarrow0. \tag{2}
$$

Indeed for $z=i(a-y)$ one has $\tau=i e^{2z}=-1+w$ with $-1/w=-1/2+(i/2)\cot y$. The modular transformation gives $e^{z/2}\vartheta_3(\tau)$ with leading term $\sqrt2(\sin y)^{-1/2}e^{-\nu\cot y}$. The next pair and its first two derivatives are exponentially smaller. Apply $(\partial_z^2-1/4)/2$, using $\partial_z^2=-\partial_y^2$ on this ray and evenness. This also proves flatness of $h_0$ at both endpoints. [Jacobi transformations](https://dlmf.nist.gov/20.7.viii)

**Construction.** Fix $t_0$ strictly inside any chosen open subinterval of $(a-e^{-R},a)$. Work first with unnormalized features and Lebesgue coefficients in $t$. On a fixed compact neighborhood of $t_0$ the change to coefficients in $dr$ is multiplication and change of variables by bounded smooth factors, incorporating $d_r$. Put $\ell=\nu/[4n(n+1)]$. Take the $n$th backward difference with step $\ell$, divide by $\ell^n$, and average its center $t_0$ backwards against a smooth probability density on $[0,\ell]$ obtained by scaling one fixed bump. This is integration against a smooth signed profile $v_n(t)$. Its $L^2$ norm is at most $(2/\ell)^n O(\ell^{-1/2})$. For large $n$ its support lies in the prescribed subinterval.

By the iterated fundamental theorem of calculus this functional is an average of $n$th derivatives at $t_0-S$, where $S$ is the sum of $n$ uniform variables on $[0,\ell]$ and the bump variable. Thus $0\le S\le\nu/(4n)$. The synthesized vertical vector is $\sqrt{s}\,\bar h_n^{(n)}(t_0-s)$, where $\bar h_n(x)=\mathbb E h_0(x-S)$. This function is flat at $-a$. For $y=\nu/n$, formula (2) has constant sign throughout $3y/4\le y-S\le y$, and gives

$$
|\bar h_n(-a+y)|\ge c\, n^{9/2}e^{-4n/3}.
$$

Taylor's integral remainder at $-a$, followed by Cauchy–Schwarz, bounds $\|\bar h_n^{(n)}\|_{L^2(-a,-a+y)}$ below by this quantity times $(n-1)!\sqrt{2n-1}\,y^{-n+1/2}$. The corresponding $s$ stay bounded away from zero, since $s$ is near $t_0+a$. The vertical norm $N_n$ is therefore at least $c_0^n(n!)^2$ for some $c_0>0$.

**The other two forms.** The unnormalized horizontal feature $\sqrt{|s|/2}\,[k(s+it)+k(s-it)]$ is holomorphic as an $L^2(ds)$ vector near $t_0$. The exact unnormalized mixed kernel is holomorphic in each parameter near $(t_0,t_0)$, with the second variable complexified from its real values. Cauchy bounds the horizontal synthesized norm by $C^n n!$ and the absolute exact energy by $(C^n n!)^2$. We also need a bound on the entire output of $G$. Its unnormalized-first-variable kernel section is holomorphic near $t_0$ into $L^2(dr)$: Log 47's estimate (7) bounds the numerator uniformly at the other cusp parameter, and $d_r^{-1}\in L^2(R,\infty)$. Its synthesized norm is at most $C^n n!$. [Uniform mixed estimate (7)](47_modular_cusp_and_fixed_point_jets.md)

Convert $v_n/N_n$ into an $r$-profile $f_n$. Then $D[f_n]=1$, $\|Gf_n\|\le C^n/n!$, and both $H[f_n]$ and $|G[f_n]|$ are bounded by $(C^n/n!)^2$. The estimate on $\|v_n\|$ gives $\|f_n\|\le C_R^n$ by Stirling. Now subtract $x_n=(PG|_X)^{-1}PGf_n\in X$. Its norm is $O_b(C^n/n!)$, and $f_n-x_n=T_G(I-P)f_n$. The exact energy changes by $-G[x_n]$ because the remainder is $G$-orthogonal to $X$. Boundedness of $D,H$ and the triangle inequalities for their square roots preserve the vertical norm up to $o(1)$ and the stated horizontal bound. Rescale to vertical norm one. This proves (1).

The source of saturation is the nonanalytic zero extension in the vertical feature. Its derivative combinations grow faster than the derivatives of the exact arithmetic kernel. On these profiles a sign proof must compare the small difference $D+E$ to $H$ at the sharp coefficient. The packet construction does not disprove that comparison.

There is also a direct obstruction to $D+E\succeq0$ on the full cusp profile space. Its unnormalized kernel $B(t,v)+B(t,-v)$ has value zero at $(0,0)$ and value $v\int_0^v h(w)h(v-w)dw>0$ at $(0,v)$ for small $v>0$. Positivity on an open cusp interval would continue to these two parameters: realize the kernel as the difference of the prime pairing on $\Phi(t)$ and the horizontal Gram, both forms continuous on the joint space of their holomorphic features. The closed span on any open interval contains the features at $0,v$ by the identity theorem. The resulting two-by-two matrix contradicts Cauchy–Schwarz. This tests absorption by the vertical energy alone before eliminating $X$.

## 2. Quantitative synthesis of a prescribed cusp probe

There is a separate estimate for a **fixed target**, as opposed to the varying profiles in (1). Use the physical half-line norm $V$ of Log 51, $\|F\|_V=\|e^{Bs}F\|_{H^1(0,\infty)}$, $B>1/2$. Set $\Phi(t)(s)=[k(s+it)+k(s-it)]/\sqrt2$ and

$$
A_R f=\int_R^{R+\log2} f(r)\Phi(t_r)\,\frac{dr}{d_r}.
$$

For each fixed real $|t_*|<a$, all sufficiently large $R$, and $0<\epsilon<1/2$, there exists $f$ with

$$
\|A_R f-\Phi(t_*)\|_V\le\epsilon,\qquad
\|f\|_2\le \exp\!\big[C_{t_*,B}\log(C_{t_*,B}/\epsilon)e^R\big]. \tag{3}
$$

Finite fixed linear combinations follow by adding the approximants with apportioned tolerances. Constants may depend on the combination.

To prove (3), choose a disk of radius $d<a$ tangent at $a$ to $\Re t=a$, centered at $a-d$, containing $t_*$. The Gaussian theta series on that disk gives $\|\Phi(t)\|_V\le C(a-\Re t)^{-K}$ for an integer $K$. For example, with $y=a-\Re t$ small and $s$ larger than a fixed constant, the absolute sums for $k(s\pm it)$ and its first $s$-derivative are bounded by $C y^{-K_1}e^{K_1s}\exp(-c y e^{2s})$ by Gaussian summation. The bounded range of $s$ costs a power of $1/y$ by the same sum. Integrating with the exponential weight costs another fixed power. Since $|a-t|^2\le2d(a-\Re t)$, $\Psi(t)=(a-t)^{2K}\Phi(t)$ is a bounded holomorphic $V$-valued function there.

Test $\Psi$ against any dual unit vector and call the resulting scalar $F$. In the middle of the observed $r$ interval, $\sup |F(t_r)|\le C\|A_R^*g\|^{2/3}$ for small adjoint norm. In fact its $L^2(dr)$ norm is at most $C\|A_R^*g\|$, since $(a-t_r)^{2K}d_r$ is bounded after increasing $K$. Its $r$-derivative is uniformly bounded by Cauchy's inequality on interior disks of radius comparable to $a-t_r$. A Lipschitz peak of height $m$ then costs at least $c m^3$ in the squared integral.

The map $w=e^{-R}[(a-t)^{-1}-(2d)^{-1}]$ sends the disk to the right half-plane. A fixed segment $I\Subset(1,2)$ on the positive real axis lies inside the middle of the observed interval for large $R$. The target maps to $w_*=c_*e^{-R}$ with $c_*>0$. The harmonic measure of the slit $I$ seen from $w_*$ is at least $c w_*$. Indeed $\int_I\log|(w+x)/(w-x)|dx$, divided by its finite maximum on $I$, is harmonic off $I$, zero on the imaginary axis, tends to zero at infinity, and is comparable to $w_*$ there near the origin along the positive axis. The maximum principle gives the lower bound. Applying the two-constants theorem to $F$ on this slit domain yields

$$
|\langle\Phi(t_*),g\rangle|\le C\|A_R^*g\|^{c e^{-R}}
\quad (\|g\|=1,\ \|A_R^*g\|\le1).
$$

Separating the cases of small and large adjoint norm gives the dual inequality $|\langle\Phi(t_*),g\rangle|\le\epsilon\|g\|+N\|A_R^*g\|$, with $N$ as in (3). Separation of closed convex sets in $V$ gives (3). The image of the Hilbert ball is weakly compact, so the indicated accuracy is attained.

There is a matching obstruction in exponential order for targets with nonzero boundary trace. Evaluation at $s=0$ is continuous in $V$. By (2) and $d_r\asymp r e^{9r/4}$,

$$
\int_R^\infty\frac{|h(t_r)|^2}{d_r^2}\,dr
\asymp R^{-2}e^{7R/2}\exp[-(\pi/4)e^R].
$$

Consequently synthesis to an accuracy preserving at least half the absolute trace of such a fixed target requires $\|f\|_2^2\gtrsim_{\rm target} R^2 e^{-7R/2}\exp[(\pi/4)e^R]$, even allowing the whole cusp tail. This particular lower bound requires nonzero trace.

At one fixed large $R$ the cost must also diverge as accuracy improves, for any target $0\le t_*<a-e^{-R}$ separated from the observed interval. Here is a bound for large $R$ relative to fixed $t_*$. On $V$ use the uniformly bounded moment functionals $(\sqrt2 M(y))^{-1}\int_{\mathbb R} e^{ys}F(|s|)ds$, $|y|\le\beta<B$. They take value $\cos(yt)$ on $\Phi(t)$ by contour shifting. Hence the function $q_N(t)=[\cos(\beta t/N)-\cos(\beta a/N)]^N$ is realized by a functional of norm at most $C2^N$ (expand in cosines). For large $N$, $q_N(t_*)\ge(c_*/N^2)^N$, while $\sup_{a-e^{-R}<t<a}|q_N(t)|\le(C_*e^{-R})^N q_N(t_*)$ by the cosine difference formula. For $\epsilon\le(c'_*/N^2)^N$ the functional on any approximant must attain half its target value in absolute value. Cauchy–Schwarz then forces

$$
\|f\|_2\ge\frac{(C_*e^{-R})^{-N}}{2\|d_r^{-1}\|_{L^2(R,\infty)}} .
$$

This applies to compactly supported profiles anywhere on the tail, or to syntheses converging in $V$. It tests the specified approximation problem directly.

**What would transfer a sign.** A fixed negative target would have a tolerance $\epsilon$ preserving a fixed negative energy, by continuity of $Q$ on $V$. An upper synthesis cost $\log\|f_R\|\le\gamma e^R+o(e^R)$ with $2\gamma<c$ would contradict Log 51's error $O(R^{-2}e^{-9R/2-c e^R})$. Estimate (3) proves the exponential scale but gives no such constant at the required tolerance. Density alone gives no cost at all.

## 3. What the eigenvalue equation forces below one

Write $w(s)=\cosh(s/2)$, $\pi_k=kw\,ds$, and let $J$ act on the pole-moment complement as in Log 51. Suppose $Jp=\lambda p$ with $0<\lambda<1$. Choose a real eigenfunction of fixed parity, set $\tau=1-\lambda$ and $f=kp$. Then $f\in L^2(w/k)$, hence $f$ lies in $L^1$ and $L^2$ with every fixed exponential weight. Both $\int e^{\pm s/2}f(s)ds$ vanish. The prime distribution is $W=A+\check A$ with $A$ from (1) of Log 51, including its pole terms.

**Weak equation.** On compact tests $g$ with the two moments zero, the polarized ground-state identity gives $Q(f,g)=-\tau\int wp\,\bar g$. The identity passes from the form core by its defining norm. The pairing with a smooth compact test also converges directly from the weighted $L^2$ bound by moving derivatives to that test in the gamma term. The annihilator of the two compact-test moment conditions is the span of $w$ and $\sinh(s/2)$. Therefore, as distributions,

$$
W*f+\tau wp=cw+d\sinh(s/2).
$$

Testing with $k$ gives $c=0$, since $W*k=0$, $\int kwp=0$ and $k$ is even. All terms can be tested by compact cutoffs of $k$: the left pairing tends to $\int f(W*k)$ by the weighted bounds, and $\int |wp|k<\infty$ by Cauchy–Schwarz. In even parity $d=0$ as well. Define the centered function

$$
u=wp-(d/\tau)\sinh(s/2).
$$

The original eigenfunction must now obey **both** identities

$$
W*f=-\tau u,\qquad k*u=0. \tag{4}
$$

The second equality holds globally in distributions, by convolving the first and using $W*k=0$. Interchange of convolutions can first be made against compact smooth tests: their convolution with $f$ has every fixed exponential decay, and the small-lag subtraction in $W$ acts on a smooth factor. In particular (4) defines the convolution even before imposing any ordinary pointwise growth bound on $p$. The function $u$ is nonzero: otherwise $p$ is proportional to $\tanh(s/2)$ and the constraints force $p=0$.

**Oscillation in both tails.** For any nonnegative compact smooth mollifier $\eta$ such that $v=u*\eta$ is nonzero, $v$ takes both signs arbitrarily far out in each tail. To prove this, $v=-W*(f*\eta)/\tau$ is smooth and $O(e^{|s|/2})$ by (1) of Log 51, Chebyshev's bound on the prime powers and the rapid decay of $f*\eta$ with its derivatives. One also has $k*v=0$. If $v$ vanishes on a right half-line, take the bilateral transform with weight $e^{ys}$ for $y>1/2$. Fubini gives $M(y)\int e^{ys}v(s)ds=0$, and positivity of $M(y)$ and Laplace uniqueness force $v=0$. If instead $v\ge0$ on $(A,\infty)$, there is a compact interval inside $(A+\delta,\infty)$ on which $v$ is bounded below by a positive number. In $k*v(t)$ as $t\to+\infty$ that interval outweighs the entire absolute contribution from $s\le A$. Indeed $k(x)\asymp e^{9x/2-\pi e^{2x}}$ for large positive $x$; a shift by $\delta$ changes the coefficient of $e^{2(t-A)}$ in the negative exponent by a factor $e^{-2\delta}<1$. The exponential growth bound on $v$ is integrable against the remaining left tail. This contradicts $k*v=0$. The other sign and the left tail follow by negation and reflection.

Ordinary PNT gives the additional unconditional restriction $(u*\eta)(s)=o(e^{|s|/2})$ at both ends. Indeed with $g=f*\eta$, the normalized positive prime sum $e^{-s/2}\sum \Lambda(n)n^{-1/2}g(s-\log n)$ tends to $\int e^{-t/2}g(t)dt=0$ as $s\to+\infty$. Apply PNT first on bounded $t$ and use Chebyshev and the rapid decay of $g$ to sum the unit-interval tails. The other prime orientation and the gamma term are $o(e^{s/2})$ from the formula for $W$. The pole term is zero. The reflected calculation uses the other pole moment. This output bound still permits oscillations.

**Why the homogeneous equation alone cannot exclude an eigenfunction.** Even the actual primes produce nonzero functions satisfying it, the moment constraints and this smoothed tail bound. Choose an even smooth bump $b$ supported in $(-1,1)$ with $-b''(0)=1$. Put $g_\epsilon=D_0[\epsilon^2 b(\cdot/\epsilon)]$, $u_0=W*g_\epsilon$, $p_0=u_0/w$. At $s=\log 2$ the prime atom at $2$ contributes $-(\log2)g_\epsilon(0)/\sqrt2$. For sufficiently small $\epsilon$ all the other atoms miss the support, the pole term vanishes, and the gamma contribution is $O(\epsilon)$ because its density is smooth there and $\|g_\epsilon\|_\infty$ is bounded. Hence $u_0\ne0$. Yet $k*u_0=0$, $\int kwp_0=\int k u_0=0$, and the odd constraint vanishes by parity. Moreover $p_0$ is in the closed form domain. Chebyshev applied to the fixed smooth test and its first derivative makes $p_0,p_0'$ bounded. Compact cutoffs converge in jump-form norm by dominated convergence, using a squared-lag bound at zero and the rapid decay of $\int k(s)k(s+l)ds$ for distant jumps. Two fixed compact moment correctors restore the constraints with coefficients tending to zero. PNT applies as above. This example tests the implication from annihilation to triviality; it leaves the first, self-consistent equation of (4) as additional information.

**What fails in a nodal argument.** The exact jump kernel also fails the ordered two-by-two minor test for variation diminution. Choose the ordered starting points $0,\log(6/5)$ and ordered destinations $\log(12/5),\log3$. The crossed jump ratios are $3$ and $2$, whereas the straight ratios $12/5$ and $5/2$ miss the atoms. Integrate the jump rates against identical nonnegative height-one smooth bumps of width $\epsilon$ about these four points, keeping the factors $k(s)k(s+l)$. Each crossed entry is bounded below by a positive constant times $\epsilon$ from its prime atom. Both straight entries are $O(\epsilon^2)$ from the smooth gamma density. The resulting determinant is strictly negative. This directly rules out a total-positivity-of-order-two proof based on those transition rates. In particular, it gives the same failure for the small-time unrestricted jump semigroup: on disjoint bump pairs its entries are $-t\mathcal E_j(\phi_i,\psi_j)+o(t)$ by the form derivative. This concerns an attempted route from tail oscillation to a contradiction; no nodal theorem for the constrained $J$ follows from the positivity of its individual jump rates.

## 4. A growth class in which the eigenvalue equation has no solution

**A subthreshold eigenfunction must have non-tempered centered output $u$.** The following proof uses the causal prime formula and only a local boundary calculation for the known theta transform. It assumes no location theorem for its zeros and defines no operator by them.

First one can take a real even smooth compact mollifier $\eta$ so narrow that $g=f*\eta$ has $Q(g,g)<0$. Here is the form-domain justification. Compact approximants to $f$ from Log 51's ground-state identity converge in $L^2(w/k)$ and are Cauchy for the signed form on differences. The prime and pole pairings are continuous in this weighted norm: each lag costs $O_B(e^{-B|l|})$ for any fixed $B>1/2$ by weighted Cauchy–Schwarz. The archimedean multiplier $\Re\psi(1/4+it/2)-\log\pi$ is bounded below and grows as $\log(2+|t|)+O(1)$. Thus the approximants converge also in the Fourier norm with weight $1+\log(2+|t|)$, and $Q(f,f)=-\tau\|p\|^2$. Mollification converges in that Fourier norm and in each fixed exponential $L^2$ weight. This proves the claim about $g$, without requiring mollification in $L^2(w/k)$.

Let $C=g*\widetilde g$, $B_0=W*C$. Both are real and even, and $B_0(0)=Q(g,g)<0$. If $u$ were tempered, (4) would give $B_0=-\tau u*\eta*\widetilde g$ smooth and of at most polynomial growth. Also $k*B_0=0$. Hence $\widehat B_0$ is supported in the discrete real zero set of $\widehat k$, by Fourier transformation and analyticity of the nonzero theta transform.

For $\Re z>1/2$, split $W=A+\check A$ as in Log 51. The positive-half-line transform obeys

$$
\int_0^\infty e^{-zt} B_0(t)dt
=\mathcal LC(z)\frac{M'(z)}{M(z)}+E_0(z), \tag{5}
$$

where $E_0$ is entire. Indeed the full bilateral transform of $A_l C(t-l)$ supplies the displayed product. Its omitted negative-$t$ part and the positive-$t$ part of $A_l C(t+l)$ both decay faster than any exponential, by the same property of $C,C'$ and the one-sided support in (1) of Log 51.

Under the polynomial growth assumption the integral in (5) is holomorphic for $\Re z>0$. On the imaginary boundary near each isolated root $i\xi_0$ of $M$ of order $m$, its continuation has at most a simple pole of residue $m\,\mathcal LC(i\xi_0)=m|\widehat g(\xi_0)|^2\ge0$. Twice the real part of its boundary value is $\widehat B_0$ in distributions by evenness and exponential damping. Locally the pole contributes $2\pi m|\widehat g(\xi_0)|^2\delta_{\xi_0}$, by the Poisson kernel limit. The holomorphic remainder has smooth real boundary value, which must vanish there because $\widehat B_0$ is supported on a discrete set. Away from these points it is already zero. Thus $\widehat B_0$ is a positive tempered measure. Testing against Gaussians approximating the identity in the physical variable gives $B_0(0)\ge0$, a contradiction.

**The smoothed correlation actually has exponential oscillations.** For the same $g$ there is a $\beta>0$ such that

$$
\limsup_{t\to\infty}e^{-\beta t}B_0(t)=+\infty,\qquad
\liminf_{t\to\infty}e^{-\beta t}B_0(t)=-\infty. \tag{6}
$$

This strengthening uses the causal identity (5) and contour integration of that particular test. Here are the details to distinguish the deduction from any assumption about zero locations. Put $D_C(z)=\mathcal LC(z)M'(z)/M(z)$. It is odd because $M$ and $C$ are even. Fourier inversion on $\Re z=b>1/2$ in the one-sided prime distribution gives $Q(g,g)=2A(C)=2\int_{(b)}D_C(z)dz/(2\pi i)$, oriented upward. If $D_C$ had no pole in the open right half-plane, oddness would give the same conclusion in the open left half-plane. Integrating on the rectangle between $-b$ and $b$ would then give $Q(g,g)\ge0$: at each enclosed pole on the imaginary axis the residue is $m|\widehat g(\xi)|^2\ge0$. This contradicts the choice of $g$.

For the horizontal edges, the theta tail gives $\log\max_{|z|\le T}|M(z)|=O(T\log(2+T))$. Jensen's formula gives $O(T\log(2+T))$ roots in that disk, counted with multiplicity. In the order-one Hadamard logarithmic derivative choose heights $T\to\infty$ separated by at least $T^{-3}$ from the imaginary parts of roots of modulus at most $2(T+b+1)$; deleting intervals from $[n,n+1]$ leaves available heights by that count. The nearby terms are polynomially bounded and the remote ones cost $O(T\sum_{|\rho|>2(T+b+1)}|\rho|^{-2})$. Conjugation gives the same separation at $-T$. Since $\mathcal LC$ decreases faster than any power on this fixed strip, the horizontal integrals vanish. On the vertical lines absolute convergence follows from (1) of Log 51 and the digamma bound. This contour calculation starts with the prime expression for this test, and uses no supplied zero exclusion.

There is consequently a pole $z_0$ with $\Re z_0>0$ for the particular product $D_C$. It is also a pole in (5). On the positive real axis $M(y)>0$, so (5) is regular there. For every $0<\beta<\Re z_0$ either eventual bound $\pm B_0(t)\le K e^{\beta t}$ would make $(K e^{\beta t}\mp B_0(t))\mathbf1_{t>T}$ a nonnegative tail whose continued Laplace transform is regular at every real point greater than $\beta$. The real-abscissa singularity theorem would force convergence and holomorphy on $\Re z>\beta$, contradicting the pole. This proves (6). All continuations in this argument concern the fixed correlation of a putative eigenfunction. [Nonnegative-tail singularity argument in Log 41](41_single_seed_signed_prime_sum.md)

The first missing step on this route is a one-sided bound of arbitrarily small exponential order for this eigenmode's correlation, or a direct argument excluding the oscillatory solutions of the self-consistent equation (4). The available $o(e^{|s|/2})$ estimate is insufficient. On the Schur side, the missing step is absorption **at coefficient one** for arbitrary profiles, or a synthesis upper bound with the transfer constant of section 2. Neither sign has been established, so this construction does not yet yield the self-adjoint dilation generator.
