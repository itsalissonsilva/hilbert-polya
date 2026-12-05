# Inequality (5) and the signed prime discrepancy

**Verdict.** The true prime discrepancy overcomes the negative smooth term on explicit families of pole-free tests in both parities. For the first even and odd profiles the limiting margins are respectively $0.00007420127\ldots$ and $0.04617286761\ldots$, in the normalization of Log 39. Both strict inequalities persist for smooth compact tests. More generally, the divisor identity gives every entry of two arithmetic moment matrices. The argument proves the sign for nonnegative combinations in every degree and for a class of mixed-sign polynomials after sufficiently many powers of the resolvent. Positivity for arbitrary signed combinations remains open and would prove (5) in full.

## Evaluating the pairing before taking its sign

Use $\lambda=1/2$, $D_0=-\partial_u^2+\lambda^2$, $G(t)=\int g(u)e^{-itu}\,du$, $C=g*\widetilde g$. For a real test in either parity, $C$ is even. Write $M(g)$ for the smooth term and $J(g)$ for the arithmetic correction. [Log 39, equation (6)](39_global_operator_audit.md)

$$
Q(g)=M(g)+J(g),\qquad M(g)=\int b(t)|G(t)|^2\,\frac{dt}{2\pi},
\qquad J(g)=-2\int_0^\infty D(v)C'(v)\,dv.
$$

Here $D(v)=2(e^{v/2}-1)-\sum_{n\le e^v}\Lambda(n)/\sqrt n$. Digamma recurrence gives $b(t)=\Re\psi(5/4+it/2)-\log\pi$. In particular $b(0)<0$.

For real $a>\lambda$ the divisor identity $\sum_{d\mid n}\Lambda(d)=\log n$ gives a generating function for the signed pairings.

$$
H(a)=\int_0^\infty e^{-av}\,dD(v)
=\frac{1}{a-\lambda}+\frac{\zeta'}{\zeta}(\lambda+a),\qquad
\int_0^\infty v^j e^{-av}\,dD(v)=(-1)^j H^{(j)}(a).
\tag{1}
$$

Indeed multiplying the Dirichlet series for $\Lambda$ by $\zeta$ gives $-\zeta'$. If $C(v)=\sum_j c_jv^j e^{-av}$ for $v\ge0$, the **actual signed autocorrelation pairing** is therefore $2\sum_j c_j(-1)^j H^{(j)}(a)$. Linearity handles several rates. For $a=\lambda$ the derivative formula means the limit from above, or integration by parts against $D$. Partial summation of classical PNT gives $D(v)\ll e^{v/2}e^{-c\sqrt v}$ for large $v$. This justifies the limiting integrations with any fixed polynomial factor. The two explicit parity margins below use (1) and the archimedean term.

Let $\mathcal W[R]$ denote (6) evaluated linearly on an even Fourier transform of the autocorrelation, $R(t^2)$, using its inverse Fourier transform for $C$. For $x=a^2-\lambda^2$, the elementary kernel $(t^2+a^2)^{-1}$ has inverse $e^{-a|v|}/(2a)$. Formula (1) computes its correction as $H(a)/a$. The Poisson integral of the real part of the digamma function computes its smooth term as $[\psi(5/4+a/2)-\log\pi]/(2a)$. This Poisson formula holds since $\psi$ is holomorphic on the indicated right half-plane and grows logarithmically there. Thus

$$
K(x):=\mathcal W[(t^2+a^2)^{-1}]
=\frac{\psi(5/4+a/2)-\log\pi}{2a}+\frac{H(a)}a
=\frac1a\frac{\xi'}{\xi}(\lambda+a).
\tag{2}
$$

The last equality follows by differentiating $\xi(s)=s(s-1)\pi^{-s/2}\Gamma(s/2)\zeta(s)/2$. The shift from $1/4$ to $5/4$ supplies the $1/s$ term. The apparent singularity at $a=\lambda$ cancels in $H$. Equation (2) evaluates the smooth and signed terms separately even where their sum is very small.

## Two strict arithmetic comparisons

Take pole-free profiles with transforms

$$
G_{e,a}(t)=\frac{t^2+\lambda^2}{(t^2+a^2)^2},\qquad
G_{o,a}(t)=itG_{e,a}(t),\qquad a>\lambda .
$$

Both vanish at $t=\pm i\lambda$. On the real axis they tend as $a\downarrow\lambda$ to $(t^2+\lambda^2)^{-1}$ and $it(t^2+\lambda^2)^{-1}$. The limiting autocorrelations on $v\ge0$ are

$$
C_e(v)=(2+v)e^{-v/2},\qquad C_o(v)=(1/2-v/4)e^{-v/2}.
$$

These are limits of autocorrelations of admissible tests. The limiting real-axis profiles themselves have poles at the two complex evaluation points. For the passage in (6), partial fractions give the prelimit $C$ and $C'$ on $v>0$ as polynomials in $v$ times $e^{-av}$ with coefficients bounded as $a\downarrow\lambda$. Equation (1) or dominated convergence after integration by parts applies.

Write $\gamma$ for Euler's constant and $\gamma_1$ for the first Stieltjes constant in $\zeta(1+z)=z^{-1}+\gamma-\gamma_1z+O(z^2)$. Then $H(\lambda)=\gamma$ and $H'(\lambda)=-2\gamma_1-\gamma^2$. The two signed corrections are $4H(\lambda)-2H'(\lambda)$ and $H(\lambda)+H'(\lambda)/2$. With $B=-\gamma-\log(4\pi)$, the full calculation is

| Parity | Smooth term $M$ | Signed correction $J$ | $M+J$ |
|---|---|---|---:|
| Even | $2B-\pi^2/4+6=-2.6838809240\ldots$ | $4\gamma+4\gamma_1+2\gamma^2=2.6839551253\ldots$ | $0.00007420127\ldots$ |
| Odd | $B/2+\pi^2/16+1/2=-0.4372696809\ldots$ | $\gamma-\gamma_1-\gamma^2/2=0.4834425485\ldots$ | $0.04617286761\ldots$ |

The smooth column follows by differentiating the digamma term in (2) with respect to $a^2$, and using $t^2/(t^2+a^2)^2=(t^2+a^2)^{-1}-a^2(t^2+a^2)^{-2}$ for the odd row. The small even margin warrants a separate rounding check. For $f(u)=1/u$ or $f(u)=(\log u)/u$ put $A_N=\sum_{k=1}^N f(k)-\int_1^N f(u)\,du-f(N)/2$. For $N=1000$ both functions are convex beyond $N$. The trapezoid remainder on each unit cell has kernel $v(1-v)/2\le1/8$, giving $0\le\gamma_f-A_N\le-f'(N)/8$ for $\gamma_f=\gamma,\gamma_1$, respectively. Evaluating these two short sums with 40-decimal interval arithmetic gives $0.00007162<Q_e<0.00007562$ and $0.04617249<Q_o<0.04617350$. The signs use no information about the zeros. [Laurent expansion and Stieltjes conventions](https://dlmf.nist.gov/25.2)

**Return to the domain of (5).** For each fixed $a>\lambda$, take $h$ with transform $(t^2+a^2)^{-2}$ or $it(t^2+a^2)^{-2}$. Even mollification and multiplication by an even smooth cutoff tending to one give $h_j\in C_c^\infty$ in the required parity. Then $D_0h_j\to g_a$ in $H^{1/4}$ and in $L^2(e^{2\sigma|u|}du)$ for $\lambda<\sigma<a$. To see this, the even inverse is $(1+a|u|)e^{-a|u|}/(4a^3)$, the odd inverse its derivative, and both belong to $H^{2+1/4}$. Mollify first and then cut off, with the exponential tails controlling the cutoff derivatives. The archimedean pairing is continuous in $H^{1/4}$. The prime pairing is continuous in the weighted norm since $|C_{fg}(v)|\le e^{-\sigma |v|}\|e^{\sigma|\cdot|}f\|_2\|e^{\sigma|\cdot|}g\|_2$ and $\sum\Lambda(n)n^{-1/2-\sigma}<\infty$. Every approximant has both pole moments exactly zero. First choose $a$ sufficiently close to $\lambda$, then take the compact approximation. This gives strict (5) and a negative smooth term in each parity on arbitrarily long supports.

There is also a purely arithmetic cone around these examples. The polarized smooth and arithmetic terms for rates $a,a'>\lambda$ tend jointly to the same entries in the table as $(a,a')\to(\lambda,\lambda)$. For instance the physical factors are exponential polynomials, and their convolutions and first derivatives are bounded by a fixed polynomial in $|v|$ times $e^{-\lambda|v|}$ even for coincident rates. The odd factor can have a jump, whose distributional derivative contributes a bounded point mass in this convolution estimate. Dominated convergence as in (1) applies. Consequently, in a common right neighborhood of $\lambda$ **every finite positive combination of these profiles** has negative $M$ and positive $Q$ in its parity. This assertion also transfers to sufficiently accurate compact $D_0$ approximants.

## The arithmetic matrices for all degrees

Put $u(t)=(t^2+1/4)^{-1}$, and define $S_k$ by $K(x)=\sum_{k\ge1}(-x)^{k-1}S_k$ near zero. Thus $\mathcal W[u^k]=S_k$ by differentiation. Every $S_k$ is obtained from finitely many Laurent coefficients of $\zeta$ at $1$ and gamma derivatives in (2). For the even profiles $u^j$ and odd profiles $it u^j$, indexed by $j\ge1$, the polarized entries are exactly

$$
E_{jl}=S_{j+l},\qquad O_{jl}=S_{j+l-1}-\tfrac14S_{j+l}.
\tag{3}
$$

Use $(t^2+1/4)/(t^2+a^2)^{j+1}$ before taking the pole-free limit, with the extra $it$ for odd tests. The compact approximation proof applies at each fixed degree. In particular (3) comes from the derivative pairing in (1) even if some zeros lie off the line.

**A sign in every degree.** All the entries in (3) are strictly positive. Here we use one piece of finite-height information in addition to the arithmetic calculation above. The paired Hadamard product for $\xi$ gives

$$
S_k=\sum_\rho \tau_\rho^k,\qquad \tau_\rho=\frac1{\rho(1-\rho)},
$$

counting multiplicity. Indeed $Z(x)=2\xi(1/2+\sqrt{1/4+x})$ is single-valued by the functional equation, and $K=2Z'/Z$. Pairing $\rho$ with $1-\rho$ gives the product factors $1+x\tau_\rho$, one per pair. The order in the variable $x$ is at most $1/2$, so no nonconstant exponential factor occurs. The first ordinate is between $14.13$ and $14.14$, and the ordinates through height $100$ have been rigorously verified to be on the line. Hence those $\tau_\rho$ are real positive, including two exceeding $1/202$. For all zeros $|\Im\rho|>14$ implies $\Re\tau_\rho\ge|\tau_\rho|/\sqrt{1+1/196}$. From (2), $S_1=2+\gamma-\log(4\pi)$, whence $\sum|\tau_\rho|<0.048$. For the tail $|\Im\rho|>100$, $|\tau_\rho|\le10^{-4}$. Thus for every $k\ge2$,

$$
S_k\ge 2(1/202)^k-0.048(10^{-4})^{k-1}>0 .
$$

For $k\ge3$, the same argument applied to $\tau_\rho^{k-1}(1-\tau_\rho/4)$ gives
$S_{k-1}-S_k/4\ge 2(1-1/784)(1/202)^{k-1}-0.048(1+10^{-4}/4)(10^{-4})^{k-2}>0$. The odd $k=2$ case is the direct signed calculation above. These estimates use multiplicities as weights throughout. [Low-zero data](https://www.lmfdb.org/zeros/zeta/) · [Platt and Trudgian's rigorous finite verification](https://arxiv.org/abs/2004.09765)

In both parities the corresponding smooth entries are **negative in every degree**. At $j+l=2$ these are the smooth entries in the table. The function $b(t)$ increases strictly with $|t|$, by the digamma series. Relative to the probability measure proportional to $u^2dt$ (even) or $t^2u^2dt$ (odd), increasing $j+l$ tilts by the decreasing function $u^{j+l-2}$. Integrating the product of the two opposite-signed differences at a pair of points shows that their covariance is nonpositive. Thus the tilted mean of $b$ stays strictly negative. It follows that for every nonzero polynomial $P(u)=\sum_{j=1}^m c_j u^j$ with $c_j\ge0$, the true signed discrepancy pays the entire negative smooth term for both $P(u(t))$ and $itP(u(t))$, with a strict margin depending on $P$. Their compact pole-free approximants inherit it.

Some mixed signs can also be handled. Fix a polynomial $P$ of arbitrary real coefficients which is nonzero at the value $\tau_0$ of at least one verified positive ordinate below height $99$. Take even profile $u^mP(u)$ and its odd partner $it u^mP(u)$. The verified zeros give nonnegative contributions, one at least $\tau_0^{2m}|P(\tau_0)|^2$ in even parity and $(\tau_0^{-1}-1/4)$ times this in odd parity. The absolute tails are $O_P(10^{-4(2m-1)})$ and $O_P(10^{-4(2m-2)})$ by the same bound on $\sum|\tau_\rho|$. Since $\tau_0=(1/4+\gamma_0^2)^{-1}>10^{-4}$ at the chosen ordinate, both forms are positive for sufficiently large $m=m(P)$. Their normalized smooth terms tend to $b(0)<0$ because powers of $u$ concentrate at $t=0$. A finite-order zero of $P(u(t))$ there changes only the polynomial factor in that concentration. This gives signed arithmetic compensation on compact approximants even with mixed basis coefficients.

**The unresolved sign has a precise matrix form.** For general coefficients the target is $E\succeq0$ and $O\succeq0$ for all finite sections. These conditions suffice for the original problem. To verify this, define the polynomial functional $\mathscr L(y^k)=S_{k+1}$. The two matrix conditions say

$$
\mathscr L(y|p|^2)\ge0,\qquad
\mathscr L((1-y/4)|p|^2)\ge0\quad\hbox{for every polynomial }p .
\tag{4}
$$

Adding a quarter of the first to the second makes $\mathscr L$ positive on squares. In the resulting polynomial Hilbert space modulo its nullspace, multiplication by $y$ has form bounds $0\le Y\le4I$. More explicitly, Cauchy–Schwarz for $\mathscr L(y\,p\bar q)$ bounds its mixed form by $4\|p\|\|q\|$, giving a bounded self-adjoint extension. The spectral measure of the constant polynomial is supported in $[0,4]$ and represents the moments. Consequently $K(x)=\int_{[0,4]}(1+xy)^{-1}d\mu(y)$ near zero and continues holomorphically off $(-\infty,-1/4]$. An off-line zero would give an uncancelled nonreal pole of $2Z'/Z$ at $x=\rho(\rho-1)$, an impossibility. This proves RH from (4), hence (5) by the full explicit formula. Conversely (5) implies (4) by compact approximation.

An attempted proof by entrywise positivity fails at the first mixed coefficient. For example, $Z_*(x)=(1+x)(1+x^2/16)$ has $S_k^*=2[1+2\cdot4^{-k}\cos(k\pi/2)]$ from $2Z_*'/Z_*$. Every $S_k^*$ is positive, but $S_2^*-2S_3^*+S_4^*=-15/64$. This is an algebraic counterexample to the inference. For the actual zeta moments, taking $p(y)=\prod_{\gamma\in F}(y-(1/4+\gamma^2)^{-1})$ removes the contributions from **any** specified finite set $F$ of verified ordinates. The low-zero domination used for the positive cone therefore cannot give (4) for arbitrary signs.

## Where inversion of the divisor identity loses the sign

One can also expose the missing estimate directly on compact tests. Fix an even pole-free $g$, let $C=C_{gg}$ have support in $[-r,r]$, and put

$$
S(A)=\sum_{n\ge2}\frac{\Lambda(n)}{\sqrt n}C(A-\log n),\qquad
V(A)=\sum_{n\ge1}\frac{\log n}{\sqrt n}C(A-\log n).
$$

For $A>r$, integration by parts gives $\int D(v)C'(A-v)\,dv=-S(A)$, with $v\in[0,\infty)$. The smooth density drops out exactly because $\int e^{-v/2}C(v)\,dv=0$. Divisor multiplication and Möbius inversion give the finite, signed identities

$$
\sum_{d\ge1}\frac{S(A-\log d)}{\sqrt d}=V(A),\qquad
S(A)=\sum_{d\ge1}\frac{\mu(d)}{\sqrt d}V(A-\log d).
\tag{5}
$$

The first equality gives a strong cancellation specific to the true integers. Put $x=e^A$, $h(y)=y^{-1/2}C(-\log y)$ for $y>0$, extending it by zero, and $j(y)=(\log y)h(y)$. Both are smooth compact functions, and $\int h=\int j=0$ since the Laplace transform of $C$ has a double zero at $1/2$ and at $-1/2$. Poisson summation gives

$$
V(A)=x^{1/2}\sum_{k\ne0}
\big[(\log x)\widehat h(2\pi kx)+\widehat j(2\pi kx)\big]
=O_{g,N}(e^{-NA})\qquad(N>0).
$$

The second equality of (5) mixes these small values with $V(A-\log d)$ at bounded arguments and with both signs of $\mu(d)$. There is no sign conclusion from the rapid decay of the first sum. For a concrete reason why the individual $S(A)$ matters, set $g_A^\pm=T_{A/2}g\pm T_{-A/2}g$. These are pole-free even and odd tests, and $Q(g_A^\pm)=2Q(g)\pm2Q(T_Ag,g)$. For $A>r$, the digamma jump kernel and the pole moments give

$$
Q(T_Ag,g)=-S(A)-\int_{-r}^r\frac{e^{-(A-w)/2}}{1-e^{-2(A-w)}}C(w)\,dw
=-S(A)+O_g(e^{-5A/2}).
$$

The leading exponential vanishes by the same pole moment. Thus positivity on these two families requires the *individual signed overlap* to obey $|Q(T_Ag,g)|\le Q(g)$ for each separation. The exact integer average in (5) supplies no such bound.

In fact a one-sided bound for a single explicit $S$ would finish the problem. Let $\phi$ be the infinite convolution of uniform probability densities on $[-2^{-j},2^{-j}]$, $j\ge1$, and take $g=D_0\phi$. This is a real even compact smooth seed. Its Fourier product of sinc factors decays faster than any power on the real axis and converges locally uniformly, with no nonreal zeros. The only additional zeros of $G$ are $\pm i/2$. For $\Re s>1/2$, the one-sided Laplace transform of $S(A)$ is

$$
-\Phi(s)\frac{\zeta'}{\zeta}(1/2+s)+E(s),\qquad
\Phi(s)=\int C(w)e^{-sw}\,dw=G(-is)^2 ,
$$

with $E$ entire since the omitted negative-$A$ part has compact support. The real pole at $s=1/2$ is canceled by $\Phi$. There are no other positive real singularities since zeta has no real zero on $(1/2,\infty)$. Every zero with real part $>1/2$ would, however, supply a genuine pole in the open right half-plane, because $\Phi$ is nonzero there at its shifted location.

If $S$ were eventually bounded on **either** side, some $c+S$ or $c-S$ would be nonnegative on a tail. The Laplace transform of a nonnegative function has a real singularity at its finite abscissa of convergence. This follows by Taylor expansion just to the right of that abscissa and monotone convergence of the exponential series. Here the transform of the tail is analytic at every positive real point, so it converges on the whole open right half-plane and has no pole there. Functional-equation symmetry then gives RH and hence (5) in both parities. Conversely RH bounds $Q(T_Ag,g)$ by $Q(g)$, which bounds $S(A)$ on both sides by the displayed relation. A one-sided bound on this particular signed Möbius sum, or positivity of the two matrices in (4), is the exact step still missing.
