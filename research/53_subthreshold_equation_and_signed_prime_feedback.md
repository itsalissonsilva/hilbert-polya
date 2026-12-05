# One substitution of the subthreshold eigenvalue equation

**Verdict.** The full equation gives a pointwise tail estimate for a putative eigenfunction. A one-sided bound for the prime sum with the eigenfunction $f=kp$ itself as weight would already give a two-sided bound for its smoothed correlation. Substituting the equation into the correlation also shows that, at $t=\log x$, only inner prime powers up to $(1/(4\pi)+\delta)\log x$ are needed, for any fixed $\delta>0$. The outer Chebyshev discrepancy still has to be paired with a signed derivative. A one-sided comparison using positive prime sampling and all real translates of the exact theta kernel fails by a fixed, quantified amount. The one-sided subexponential bound and the global dilation generator remain open in this construction.

## 1. What the full equation gives pointwise

Use the normalization of Logs 51–52. Write $w(s)=\cosh(s/2)$, $m=k/w$, $V=1/m$, $a_n=\Lambda(n)/\sqrt n$ and $T_hf(s)=f(s-h)$. Let $\Gamma$ be the archimedean Fourier multiplier $\Omega(\xi)=\Re\psi(1/4+i\xi/2)-\log\pi$, and let $P=\sum_{n\ge2}a_n(T_{\log n}+T_{-\log n})$. The Weil distribution acts by $\Gamma-P$ on inputs with both pole moments zero. Assume a real parity eigenfunction $Jp=\lambda p$, $0<\lambda<1$. Put $\tau=1-\lambda$, $f=kp$. For the real multiplier $d$ of Log 52 the full equation is

$$
(\Gamma+\tau V)f=P f+d\sinh(s/2),\qquad
u=Vf-(d/\tau)\sinh(s/2),\qquad
\int e^{\pm s/2}f(s)\,ds=0. \tag{1}
$$

Here $d=0$ in even parity. Initially $f\in L^2(V\,ds)$ and has finite logarithmic Fourier energy. In particular $f$ lies in $L^1$ and $L^2$ with every fixed exponential weight. [Definition of the form](51_prime_side_theta_schur_complement.md) · [Weak equation and form-domain justification](52_even_schur_absorption_and_subthreshold_modes.md)

We obtain a continuous representative with

$$
\begin{split}
\tau u(s)&=\sum_{n\ge2}a_n f(s-\log n)+O_f(e^{-5s/2})\quad(s\to+\infty),\\
p(s)&=(d/\tau)\tanh(s/2)+o(1)\quad(|s|\to\infty),\qquad |f(s)|\le C_f k(s). \tag{2}
\end{split}
$$

**Exterior coercivity.** Put $r_0=k\tanh(s/2)$ and $f_c=f-(d/\tau)r_0$, so $Vf_c=u$. For a smooth cutoff $\chi_j$ supported on $[j-1,j+2]$ and equal to one on $[j,j+1]$, let $z=\chi_j f_c$. Choose the cutoffs by translation. Equation (1) gives

$$
(\Gamma+\tau V)z=\chi_j(Pf-(d/\tau)\Gamma r_0)+[\Gamma,\chi_j]f_c .
$$

The commutator is uniformly bounded on ordinary $L^2$: the gamma jump density is $j_\gamma(l)=e^{-|l|/2}/(1-e^{-2|l|})$, and the cutoff difference costs $O(\min(1,|l|))$. Also $\Gamma r_0\in L^2$. On the enlarged shell $\|Pf\|_2=O_f(e^{|j|/2})$. Indeed the prime mass with $h\le\log n<h+1$ is $O(e^{h/2})$ by Chebyshev, and the two translated $L^2$ norms of $f$ there cost $O_b(e^{-b|j\mp h|})$ for any fixed $b>1/2$. Consequently $\Gamma z\in L^2$ on the whole line for each $j$.

Set $M=\sqrt m$. In the gamma jump form expand $\Re\langle\Gamma z,Vz\rangle$ into $\Omega(0)\|\sqrt Vz\|^2$, the nonnegative gamma jump energy of $\sqrt Vz$, and the correction

$$
-\tfrac12\int j_\gamma(l)(M(s+l)-M(s))^2
       \Re\{(Vz)(s+l)\overline{(Vz)(s)}\}\,ds\,dl .
$$

This identity follows by expanding the two squared differences. Multiplication by the smooth weights on the support of $z$ preserves the gamma form domain, by the same cutoff-difference estimate. Both endpoints of the last integrand lie on the enlarged shell whenever their product is nonzero. The suprema of $M$ and $|M'|$ there tend to zero by the theta tails, and $\int j_\gamma(l)\min(1,l^2)dl<\infty$. The correction and the possibly negative constant term are therefore bounded below by $-o(1)\|Vz\|^2$. Testing the equation for $z$ against $Vz$ gives

$$
(\tau-o(1))\|\chi_j u\|_2\le\|\chi_j Pf\|_2+O_f(1)
\qquad (|j|\to\infty). \tag{3}
$$

It follows that $\|Vf\|_{L^2(j,j+1)}=O_f(e^{|j|/2})$ and $f\in L^2(V^{2-\alpha}ds)$ for every $0<\alpha<1$. The last implication uses double-exponential growth of $V$ to sum the shell bounds.

**One derivative.** For clarity, consider the uncompressed symmetric form of $H=\Gamma-P+\tau V$ on the space $\mathcal D$ with squared norm

$$
\int V|h|^2+\int (1+\log(2+|\xi|))|\widehat h(\xi)|^2\,d\xi .
$$

The prime form is infinitesimally bounded relative to $\int V|h|^2$. In fact $\|M T_{\pm\log n}M\|\le C_\alpha e^{-\alpha n}$ for any $\alpha<\pi$. This follows from $m(s)\ll_\alpha e^{-\alpha e^{2|s|}}$ and $e^{2|s|}+e^{2|s-\log n|}\ge2n$. Split the prime sum at a fixed cutoff and bound the finite part on unweighted $L^2$. Since $\Omega(\xi)=\log(2+|\xi|)+O(1)$, adding a fixed multiple of $\|h\|_2^2$ to the form of $H$ gives coercivity on $\mathcal D$. The embedding $\mathcal D\hookrightarrow L^2$ is compact by spatial confinement and the growing Fourier weight. Thus

$$
\|h\|_{\mathcal D}\le C_\tau(\|Hh\|_{\mathcal D'}+\|h\|_{H^{-1}}).
$$

Otherwise a sequence of $\mathcal D$-unit vectors with the right side tending to zero would converge to zero in $L^2$ by compactness, contradicting shifted coercivity. The weak equation extends to $\mathcal D$ by density (smooth cutoff and mollification). For $|l|$ small, $T_lf\in\mathcal D$ by (3). Applying $H$ to $(T_lf-f)/l$ gives the translated difference quotient of $d\sinh(s/2)$ and the term $\tau[V(s)-V(s-l)]f(s-l)/l$. The former is bounded in $\mathcal D'$; the latter is bounded in $L^2(V^{-1}ds)$ by (3). More explicitly,

$$
\frac{|V(s)-V(s-l)|^2}{l^2 V(s)}\le C V(s-l)^{3/2}.
$$

Indeed $|(\log V)'(s)|\ll 1+e^{2|s|}$ by the differentiated theta series. The leading asymptotic $\log V(s)\sim\pi e^{2|s|}$ gives $C^{-1}V(y)^{1-\alpha}\le V(y+h)\le C V(y)^{1+\alpha}$ uniformly for $|h|$ sufficiently small for each $\alpha>0$. The mean value theorem then gives the displayed inequality by choosing $\alpha$ small. The difference quotients are bounded in $H^{-1}$ by $\|f\|_2$. Weak compactness in $\mathcal D$ proves $f'\in\mathcal D$.

**Extracting the arithmetic tail.** The local $H^1$ norm of $f$ now decays faster than any fixed exponential. In $\Gamma f$ the jumps with $|l|<1$ cost at most this local norm times $C\int_0^1 l^{-1/2}dl$ by Cauchy–Schwarz on the difference of $f$. For $l\ge1$ the density is $e^{-l/2}+O(e^{-5l/2})$. The first term in its convolution with $f(s-l)$ cancels by $\int e^{y/2}f(y)dy=0$, up to the rapidly decreasing omitted tail $y>s-1$. The other lag orientation is rapidly decreasing. Hence $\Gamma f(s)=O_f(e^{-5s/2})$ for $s\to+\infty$. The same holds at the other end by parity. The prime sum with argument $s+\log n$ is rapidly decreasing by the local $H^1$ estimate. These representations converge locally uniformly, so the weak equation gives the first line of (2) pointwise.

Ordinary PNT gives $e^{-s/2}\sum_n a_n f(s-\log n)\to\int e^{-v/2}f(v)dv=0$. Use $e^{-s}\sum_n\Lambda(n)\delta_{n/e^s}\to dy$ on compact subintervals of $(0,\infty)$ against the continuous weight $y^{-1/2}f(-\log y)$; Chebyshev and the rapid tails control the rest. This proves the second line of (2), including both tails by parity. The pointwise conclusion concerns the actual eigenfunction before the smoothing defining $B$. [Selberg's elementary PNT](https://www.math.lsu.edu/~mahlburg/teaching/handouts/2014-7230/Selberg-ElemPNT1949.pdf)

**A one-sided estimate on the raw forcing suffices.** Set $P_f^+(t)=\sum_{n\ge2}a_n f(t-\log n)$. Suppose $\sigma P_f^+(t)\le K e^{\epsilon t}$ eventually for one sign and one $\epsilon>0$. By (2) the same upper estimate, with a changed constant, holds for $\sigma u$. Write $\mathcal M(z)=\int e^{zs}k(s)ds$ and $\mathcal L f(z)=\int e^{-zs}f(s)ds$. The one-sided prime distribution $A$ of Log 51 gives, initially for $\Re z>1/2$,

$$
-\tau\int_0^\infty e^{-zt}u(t)dt
=\mathcal L f(z)\frac{\mathcal M'(z)}{\mathcal M(z)}+E_f(z),
$$

with $E_f$ entire. Indeed the whole-line transform of $A_l f(t-l)$ is the displayed product. The omitted negative-$t$ part and the positive-$t$ contribution of $A_l f(t+l)$ decrease faster than every exponential. For the subtraction at $l=0$ this follows from the local $H^1$ estimate just proved. Since $\mathcal M(y)>0$ for real $y$, the continued transform is regular on the positive real axis. Apply the real-abscissa singularity theorem to the nonnegative tail $(K'e^{\epsilon t}-\sigma u(t))\mathbf1_{t>T}$. Its integral converges at every real $b>\epsilon$, hence $\int_{\mathbb R}e^{-b|t|}|u(t)|dt<\infty$ by parity. From $B=-\tau u*\eta*\widetilde g$ with $g=f*\eta$, the rapid decay of the last two factors gives $|B(t)|\le C_b e^{b|t|}$. This proves the claimed transfer even though $g$ changes sign. One such one-sided estimate for each $\epsilon>0$ would therefore contradict Log 52. Equivalently, the right-half-plane pole detected there for $\mathcal L(g*\widetilde g)\mathcal M'/\mathcal M$ survives in $\mathcal L f\,\mathcal M'/\mathcal M$, because the first multiplier is a product containing $\mathcal L f$. Thus the signed estimate already fails on both sides for the raw forcing if a subthreshold eigenpair exists. This argument deduces pole detection only conditionally, from that eigenpair. [Nonnegative-tail argument](41_single_seed_signed_prime_sum.md) · [Detected pole for the smoothed correlation](52_even_schur_absorption_and_subthreshold_modes.md)

## 2. Feed the equation into one factor of the correlation

Fix the even real smooth compact mollifier $\eta$ of Log 52 for which $g=f*\eta$ has $Q(g,g)<0$. Let $C=g*\widetilde g$, $B=W*C$, so $B(0)<0$. Write $P_{\le N}$ for the finite prime sum in (1), and define

$$
f_N=\frac{m}{\tau}\big(P_{\le N}f-\Gamma f+d\sinh(\cdot/2)\big),
\qquad g_N=f_N*\eta,\qquad C_N=g_N*\widetilde g. \tag{4}
$$

All terms are determined by the same eigenfunction. This is one substitution of (1); no eigenfunction of a truncated operator is used. The multiplier correction is retained in odd parity. The other factor $g$ still has both zero pole moments. Consequently $C_N$ is real and even and has both zero pole moments **for each $N$**, although $f_N$ need not satisfy them.

The exact truncation error is $f-f_N=mP_{>N}f/\tau$. By (2), for every $b>0$ and $0<\alpha<2\pi$,

$$
\|m T_{\pm\log n}f\|_{L^1(e^{b|s|}ds)}\le C_{b,\alpha,f}e^{-\alpha n}.
$$

Indeed $m(s)|f(s\mp\log n)|$ is bounded by the product of two full theta tails. Apply the inequality $e^{2|s|}+e^{2|s\mp\log n|}\ge2n$, reserving a small part of the first tail to absorb $e^{b|s|}$ and integrate. Summation against $a_n$ and the compact mollifier give, for any such $\alpha$,

$$
\sup_s e^{b|s|}|(C-C_N)^{(j)}(s)|\ll_{b,\alpha,j,f,\eta,\tau} e^{-\alpha N} .\tag{5}
$$

Here one can use a slightly larger exponent below $2\pi$ before summation. Also $|P_{\le N} f(s)|\ll e^{|s|/2}$ uniformly in $N$, by Chebyshev and (2). Equation (4) therefore gives $|f_N|\ll k$ uniformly in $N$. Compact smoothing, followed by convolution of the two theta tails, yields $|C_N^{(j)}(s)|\le C_j\exp(-c e^{|s|})$ uniformly in $N$ for each fixed $j$.

Fix $\delta>0$ and take $N=N(t)=\lceil(1/(4\pi)+\delta)t\rceil$. The cost of (5) in the outer prime sum is $O(e^{t/2-\alpha N})$ by the same unit-interval Chebyshev bound. Choosing $\alpha<2\pi$ sufficiently close to $2\pi$ makes this $O(e^{-c_\delta t})$. For $B=W*C$, the pole is zero, the gamma term is $O(e^{-5t/2})$ by the calculation above for $C$, and the prime terms with argument $t+\log n$ decrease faster than any exponential. It follows that

$$
B(t)=-\sum_{q\ge2}\frac{\Lambda(q)}{\sqrt q}\, C_{N(t)}(t-\log q)+O(e^{-c_\delta t}).
\tag{6}
$$

In particular the inner prime cutoff is logarithmic in the outer multiplicative scale $x=e^t$. The constants may depend on the fixed eigenpair and smoothing; uniformity in $\lambda\uparrow1$ is unnecessary here.

## 3. The signed estimate and a failed one-sided comparison

Let $E(y)=\psi(y)-y$, where $\psi(y)=\sum_{n\le y}\Lambda(n)$. Because $C_N$ has zero pole moments, the continuous main term $\int_0^\infty y^{-1/2}C_N(t-\log y)dy$ vanishes exactly. Stieltjes integration by parts in (6) gives

$$
B(\log x)=-x^{-1/2} I(x)+O(x^{-c_\delta}),\qquad
I(x)=\int_{\mathbb R} E(xe^{-s})\,e^{s/2}
          \left(C_{N}'(s)+\tfrac12 C_{N}(s)\right)ds,
\quad N=N(\log x). \tag{7}
$$

The plus sign on $C_N/2$ comes from differentiating $y^{-1/2}C_N(t-\log y)$. No differentiation of $N$ is involved. For every $A>0$ the integral for $x^{-1/2}I(x)$ can be restricted to $|s|\le\log\log x+L_A$ with error $O_A(x^{-A})$, by the uniform double-exponential tail and $|E(y)|\ll y$. Thus the outer prime scale in (6) can likewise be restricted to $x/(K_A\log x)\le q\le K_A x\log x$ by Chebyshev. The outstanding estimate is an eventual $\sigma_\epsilon I(x)\le C_\epsilon x^{1/2+\epsilon}$ for each $\epsilon>0$, with a sign fixed in $x$. Equation (4) specifies the exact combination of the gamma, short prime and multiplier terms that must be kept in this integral.

There is a quantitative obstruction even to signed majorization. Define the positive prime sampling functional and its smooth limit on even tests by

$$
\nu_t(F)=\frac1{w(t)}\sum_{q\ge2}a_q k(t-\log q)F(t-\log q),
\qquad d\mu(s)=2w(s)k(s)\,ds .
$$

The latter is a probability measure since $\int e^{s/2}k(s)ds=1/2$. Consider the even tests

$$
r_h(s)=\frac{k(s-h)+k(s+h)}{2k(s)},\qquad h\in\mathbb R.
$$

Here each individual $\mu(r_h)=\cosh(h/2)$ is finite. The exact identity $W*k=0$ gives $\nu_t(r_h)=\mu(r_h)+O_h(e^{-t})$ for every fixed $h$. Indeed $\sum_q a_q k(v-\log q)=w(v)+O(e^{-v/2})$ as $v\to+\infty$: the pole convolution is $w(v)$, the gamma tail is $O(e^{-v/2})$ and the opposite prime orientation is rapidly decreasing. Apply this at $v=t\pm h$.

For the raw forcing in even parity the eigenfunction itself gives a witness against this comparison. Here $u=wp$ and $k*u=0$ by (1) and $W*k=0$. Thus $\mu(pr_h)=0$ for every $h$, whereas $\mu(p^2)>0$. The new bound $p\in L^\infty$ makes this a bounded separating functional. Any one-sided envelope of $p$ from the translate span incurs $\mu$-mass error at least $\mu(p^2)/\|p\|_\infty$. This applies directly to $P_f^+(t)=w(t)\nu_t(p)$. The next argument covers the actual correlation in both parities.

The natural one-sided comparison would majorize or minorize $F_N=C_N/k$ using linear combinations of the $r_h$, and apply this accurate quadrature. It fails even if the coefficients, rank and shifts depend arbitrarily on $N$, before their quadrature errors are considered. There exists $\gamma>0$ such that for every sufficiently large $N$,

$$
\begin{array}{ll}
r\ge F_N\ \mu\text{-a.e.} &\Longrightarrow\ \mu(r-F_N)\ge\gamma,\\
r\le F_N\ \mu\text{-a.e.} &\Longrightarrow\ \mu(F_N-r)\ge\gamma
\end{array}
\quad
\left(r\in\overline{\operatorname{span}\{r_h\}}^{\,L^1(\mu)}\right). \tag{8}
$$

For the witness choose a fixed nonnegative even smooth compact unit-mass bump $\theta$ sufficiently narrow that $(B*\theta)(0)<0$, possible since $B(0)=Q(g,g)<0$. The even function $z=(W*\theta)/w$ is bounded: Chebyshev bounds the prime component by $O(e^{|s|/2})$, the pole has this growth, and the gamma component is bounded. The theta null identity gives $\mu(zr_h)=0$ for every real $h$. But

$$
\mu(zF_N)=2\int (W*\theta)(s) C_N(s)\,ds
  \ \longrightarrow\ 2(B*\theta)(0)<0
$$

by (5), evenness and convolution. Thus $\|z\|_\infty\|F_N-r\|_{L^1(\mu)}\ge|\mu(zF_N)|$ for every $r$ in the stated closure. For a one-sided envelope its $L^1$ distance is exactly the excess mass in (8). Equivalently, $\mu$ can be tilted to the two positive probabilities $(1\pm a z)\mu$ for sufficiently small $a>0$. They agree on every $r_h$ and give separated values on $F_N$. The gap is conditional only on the candidate eigenpair. Its construction uses its negative smoothed energy and the actual prime-side distribution.

The closure in (8) is used for the mass bound. Prime samples are taken on the actual continuous finite combinations; almost-everywhere domination by such a combination implies pointwise domination since $\mu$ has everywhere positive density.

For scale, $\mu(F_N)=0$ while $\nu_t(F_N)$ times $w(t)$ is the sum in (6). A majorant's fixed excess mass therefore contributes order $e^{t/2}$ to a bound obtained by using its smooth mass. It cannot yield the needed $O_\epsilon(e^{\epsilon t})$ by that procedure. Separating the signs directly loses the same scale: PNT, (5) and Chebyshev give

$$
\sum_q a_q(C_{N(t)})_\pm(t-\log q)
\sim \tfrac12 e^{t/2}\int_{\mathbb R}e^{-s/2}|C(s)|\,ds
$$

for each sign. The common coefficient is positive since $C(0)=\|g\|_2^2>0$, and the two coefficients agree by the pole moment. The unresolved arithmetic information is their imbalance, equivalently the sign and size of (7) for the specific weight obtained from (1). The argument proves neither $J\ge I$ nor the global Weil sign.
