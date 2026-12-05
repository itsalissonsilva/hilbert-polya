# Signed prime pairs and a test for positive Weil representations

**Verdict.** I did not prove a fixed power saving for $T$ or construct the global self-adjoint operator. I obtained an unconditional signed estimate for the actual two-prime correlation left by a joint treatment of Vaughan’s sum. If $R(x)$ is the even-shift error relative to the Hardy–Littlewood singular series in (1), then

$$
\liminf_{x\to\infty}\frac{R(x)}x=-c_h>39 .
$$

The constant is specified in (4). In particular an $o(x)$ signed error is false for this seed. A one-sided **upper** bound of order $x^{2-\eta}$, for any fixed $\eta>0$ smaller than one, remains unproved. A separate attempt to represent the exact Weil form by positive squares fails already for one prime. A compact pole-free test disproves that representation in each parity.

## A joint comparison for Vaughan’s sum

**Proposed lemma.** Use local congruence densities for two primes to estimate the square of the *whole* surviving sum. With $w_n=h(n/x)$, $h(y)=y^{-1/2}C(-\log y)$ on $y>0$ and zero elsewhere, the desired input is, for some fixed $0<\eta<1$ and all sufficiently large real $x$,

$$
R(x)=\sum_{\substack{n,m\ge1,\ n\ne m\\n\equiv m\pmod 2}}
 \big[\Lambda(n)\Lambda(m)-\mathfrak S(n-m)\big]w_nw_m
\ \le C_\eta x^{2-\eta}. \tag{1}
$$

Here $\mathfrak S(k)$ is zero for odd $k$, and for nonzero even $k$ it is
$2C_2\prod_{p\mid k,\,p>2}(p-1)/(p-2)$, where $C_2=\prod_{p>2}(1-(p-1)^{-2})$. These are the local densities from the two forbidden residues modulo each prime. The attempted gain is the cancellation of their off-diagonal sum against the true diagonal. Replacing the actual two-prime correlations by these densities requires a separate error estimate. [Montgomery and Soundararajan, *Primes in short intervals*](https://arxiv.org/abs/math/0409258)

The dependency on earlier logs is short. For $x>e^2$, Möbius inversion gives $T(x)=\sum_n\Lambda(n)w_n$. For both cutoffs in Log 43, its equation (2) identifies this with the signed bilinear sum up to $O_{a,B}(x^{-B})$ for fixed $1/2<a<1$ and every fixed $B$. This uses the two zero Poisson modes and $(\log q)^2/\log x\to\infty$. Chebyshev gives $T=O(x)$, so the squares also agree to every inverse power. No positive part is taken at any divisor or before any cross term. The support $[e^{-2}x,e^2x]$ and the smooth zero extension of $h$ apply at every real scale. [Log 43, Lemma 1](43_vaughan_prime_sum.md)

Write

$$
M(x)=\sum_n\Lambda(n)^2 w_n^2+
     \sum_{n\ne m}\mathfrak S(n-m)w_nw_m,\qquad
P_2(x)=\sum_{j\ge1}(\log 2)h(2^j/x).
$$

Keeping ordered pairs gives the exact identity

$$
T(x)^2=M(x)+R(x)+2P_2(x)(T(x)-P_2(x)). \tag{2}
$$

There are $O(1)$ powers of two in the support, so $P_2=O_h(1)$. The prime number theorem against this fixed smooth weight gives $T=o(x)$ since $\int h=0$. The actual odd-shift term in (2) is therefore $o(x)$.

### The signed model including its diagonal

Put $A(v)=\int_{\mathbb R}h(y)h(y+v)\,dy$ and $A_0=A(0)$. It is even and compactly supported, with $\int_0^\infty A(v)\,dv=(\int h)^2/2=0$. At every integer shift $k$, Poisson summation gives
$\sum_n w_n w_{n+k}=xA(k/x)+O_{B,h}(x^{-B})$. The translated products have uniformly bounded derivative norms, and both sides vanish for $|k|>(e^2-e^{-2})x$. Since $\mathfrak S(k)\ll_\epsilon |k|^\epsilon$, the full off-diagonal equals $2x\sum_{k\ge1}\mathfrak S(k)A(k/x)$ to arbitrary inverse power.

For $\Re s>1$ the Dirichlet series of $\mathfrak S(k)$ is $\zeta(s)\zeta(1+s)B(s)$ with

$$
B(s)=2^{1-s}C_2(1-2^{-1-s})
\prod_{p>2}\left(1+\frac{p^{-s}}{p-2}\right)(1-p^{-1-s}).
$$

Expanding the even-shift product verifies the formula. The combined factors converge absolutely and locally uniformly on $\Re s>-1/2$ and are bounded on every closed substrip there. Direct substitution gives $B(0)=1$. The two log derivatives cancel at zero at each odd prime, and likewise in the factor at 2, so $B'(0)=0$. Write $\mathcal MA(s)=\int_0^\infty A(v)v^{s-1}dv$ and $A_*=\lim_{s\to0}(\mathcal MA(s)-A_0/s)$. Mellin inversion can be shifted to $\Re s=-1/2+\epsilon$ for $0<\epsilon<1/2$. Smoothness gives rapid vertical decay there by integration by parts after continuing past the constant term at zero. The pole at $s=1$ is canceled by $\mathcal MA(1)=0$. Using $\zeta(0)=-1/2$ and $\zeta'(0)=-\log(2\pi)/2$ at the double pole at zero gives the off-diagonal

$$
-xA_0\log x-x\big[(\gamma_{\rm E}+\log(2\pi))A_0+A_*\big]
+O_{h,\epsilon}(x^{1/2+\epsilon}).
$$

The actual diagonal equals $xA_0\log x+x\int h(y)^2\log y\,dy+o(x)$ by partial summation of the quantitative prime number theorem. Replacing higher prime powers by the prime-only diagonal here costs $O(\sqrt x\log^3 x)$. The second integral is zero because $C$ is even. Thus **all** of the $x\log x$ diagonal cancels, and

$$
M(x)=c_h x+o(x),\qquad c_h=-(\gamma_{\rm E}+\log(2\pi))A_0-A_* . \tag{3}
$$

For the sign, let $G(t)=(t^2+1/4)\prod_{j\ge1}\operatorname{sinc}(2^{-j}t)$ as in Log 41. The constant has the useful expression

$$
c_h=\int_{\mathbb R}|G(t)|^4
     \big[\Re\psi(1/2+it)-\log(2\pi)\big]\,\frac{dt}{2\pi}. \tag{4}
$$

To verify the normalization, in $\mathcal MA(s)$ set the two positive arguments of $h$ equal to $\exp(b-u/2)$ and $\exp(b+u/2)$, $u>0$. The integral becomes
$\int_0^\infty(2\sinh(u/2))^{s-1}\int e^{sb}C(b-u/2)C(b+u/2)\,db\,du$.
Evenness in $b$ lets us replace $e^{sb}$ by $1$ with an $O(s)$ error in the full integral as $s\downarrow0$, since $b,u$ are bounded on the support. The inner correlation now has Fourier weight $|G(t)|^4$. For $0<s<1$ the cosine transform of $(2\sinh(u/2))^{s-1}$ on $u>0$ is $\Re\,\mathrm B((1-s)/2+it,s)$ by the substitution $e^{-u}$. Its finite part at zero is $-\gamma_{\rm E}-\Re\psi(1/2+it)$. Interchanging the finite part with the $t$ integral follows by subtracting the cosine at $t=0$ and using $|1-\cos(tu)|\le t^2u^2/2$ near zero, together with rapid decay of $G$. Also $A_0=\int |G|^4dt/(2\pi)$. Substitution in (3) proves (4).

**Sign certificate.** To test positivity of the proposed pair model, rational interval bounds on (4) give
\[
\pi c_h\le-\frac{1351457}{10000}+\frac{953}{80}
=-\frac{308083}{2500}.
\]
The first bound covers $0\le t\le32$ in intervals of length $1/16$. It bounds the first eight sinc factors by their midpoint Taylor polynomials with remainder and bounds the unused product from below using $\operatorname{sinc}u\ge1-u^2/6$. The digamma series is bounded from above by summing 64 terms and bounding its decreasing tail by an integral. Where the symbol upper bound is negative, the calculation uses the **lower** bound on $|G|^4$. Above 32 the symbol is at most $\log t$ and the first five sinc denominators give $|\prod\operatorname{sinc}(2^{-j}t)|\le2^{15}t^{-5}$. The code uses exact rational arithmetic and rounds outward. [Reproduce the sign certificate](../scripts/verify_prime_pair_variance_sign.py)

### What fails on the true prime pairs

Equations (2)–(4) give the unconditional **pointwise** identity $R(x)/x=S(\log x)^2-c_h+o(1)$. Log 41 gives arbitrarily late zeros of the continuous function $S$, using one verified line zero and the theta identity. This proves the liminf in the verdict. In particular the estimate $R=o(x)$ fails on the true coefficients even if every nontrivial zero lies on the line. [Log 41, section 4](41_single_seed_signed_prime_sum.md)

For the weaker upper comparison (1), a constant-factor upper sieve on favorable pairs loses too much. In fact the true and modeled positive subtotals both equal $x^2[(\int h_+)^2+(\int h_-)^2]+o(x^2)$, with $h_\pm=\max(\pm h,0)$. For the true pairs apply PNT separately to the two continuous weights and remove the diagonal and the powers of two. For the model use $\sum_{k\le y}\mathfrak S(k)\sim y$ against the two continuous autocorrelations by Riemann summation. This mean follows by expanding the even Euler product over odd squarefree $d\mid k$ with coefficients $\prod_{p\mid d}(p-2)^{-1}$ and applying dominated convergence after division by $y$. The normalizing product is $C_2\prod_{p>2}(1+1/[p(p-2)])=1$. The coefficient of $x^2$ is positive. Hence even if the negative subtotal is evaluated exactly, a fixed relative excess in the upper factor for the favorable pairs costs $\gg x^2$. This is where a termwise two-prime comparison fails.

Nor does arithmetic-progression distribution of one prime to Bombieri–Vinogradov accuracy supply the missing signed comparison by itself. As a test of that inference only, set
$\Lambda_*(n)=\Lambda(n)(1+e^{-a\sqrt{\log n}}\cos(\log n))$ for $n\ge2$, with $a>0$ small. This nonnegative weight has the same prime-power support. Its difference from $\Lambda$ costs $o_B(X/(\log X)^B)$ even after summing the maximal progression errors over moduli $d\le\sqrt X$. For $n\ge\sqrt X$ use $(X/d+1)\log X\,e^{-a\sqrt{\log X/2}}$ per modulus, and below $\sqrt X$ use $(\sqrt X/d+1)\log X$. Yet its smoothed sum has the additional term
$x e^{-a\sqrt{\log x}}(\Re[x^i\mathcal Mh(1+i)]+o(1))$ by the ordinary PNT on the fixed support. The factor $\mathcal Mh(1+i)$ is nonzero by Log 41’s seed product. The original $T$ is smaller, by the quantitative PNT for sufficiently small $a$. On some unbounded sequences the modified square therefore exceeds every $O(x^{2-\eta})$. Its true diagonal is still $xA_0\log x+O(x)$ and its congruence-density model is unchanged. This tests only the proposed use of one-prime distribution. The modified weight does not satisfy $\mathbf1*\Lambda=\log$.

What is missing is a joint upper estimate for the **even-shift** errors in (1). If (1) held, (2)–(3) would give $|T(x)|\ll x^{1-\eta/2}$ and exclude all zeros with $\Re\rho>1-\eta/2$. Bounds for every $\eta<1$ would give the single-seed endpoint. No positive $\eta$ is established for the true remainder by these inputs, so there is no exponent to iterate.

## A different attempt at a positive representation

**Proposed positive summand.** For one prime $p$, map a pole-free compact smooth test $g$ to

$$
J_p g=\big(\sqrt{(\log p)p^{-j/2}}\,(T_{j\log p}g-g)\big)_{j\ge1}
\quad\text{in }\bigoplus_{j\ge1}L^2(\mathbb R).
$$

Here $T_vg(u)=g(u-v)$. This bounded map intertwines all translations with ordinary unitary translations in each copy. Polarization of its squared norm gives the full signed Euler tower of $p$ in the explicit formula and the diagonal $2\sum_{j\ge1}(\log p)p^{-j/2}\langle f,g\rangle$. The proposed first step is $Q(g,g)\ge\|J_pg\|^2$ for all $g=D_0h_1$, $D_0=-\partial_u^2+1/4$. A positive remainder would then account for the other contributions. **The inequality is false for every prime, in both parities.**

Use the arithmetic theta kernel $k$ with Fourier transform $\widehat k(z)=\xi(1/2+iz)$, normalized as in Log 41. For $v\ge0$ it is $e^{v/2}\sum_{n\ge1}(4y_n^2-6y_n)e^{-y_n}$ with $y_n=\pi n^2e^{2v}$, extended evenly by theta inversion. Take an even smooth cutoff $\chi_R$ equal to one on $[-R,R]$, zero outside $[-R-1,R+1]$, with each derivative bounded uniformly in $R$. Put $g_R=D_0(\chi_R k)$. Its Fourier limit

$$
F_\infty(z)=(z^2+1/4)\xi(1/2+iz)
$$

vanishes at every nontrivial spectral node $z_\rho=(\rho-1/2)/i$. On $|\Im z|\le1/2$, integration by parts gives
$|\widehat g_R(z)-F_\infty(z)|\ll_{N,c}(1+|z|)^{-N}e^{-c e^{2R}}$
for each $N$ and $0<c<\pi$. Indeed each fixed derivative of the theta series on its tails is bounded by $e^{O_N(|v|)}e^{-\pi e^{2|v|}}$. The exact Weil sum pairs $z_\rho$ with $\bar z_\rho$, also a spectral node. The zero count now gives

$$
|Q(g_R,g_R)|\ll_c e^{-2c e^{2R}},\qquad
\lim_{R\to\infty}\|J_pg_R\|^2=\|J_pD_0k\|^2>0. \tag{5}
$$

The strict sign follows already from $j=1$, since a nonzero $L^2(\mathbb R)$ function cannot be periodic. Replacing $g_R$ by its derivative proves (5) for odd tests as well. Thus one sufficiently large **fixed compact test** rules out a positive remainder. The same test defeats a finite-family limiting construction that retains this positive prime summand. [Exact Weil pairing, Log 39, equation (1)](39_global_operator_audit.md) · [Theta transform, Log 41, section 4](41_single_seed_signed_prime_sum.md)

There is a necessary condition on less local positive maps too. Suppose nonnegative measures $\nu_i$ realize translation Gram forms $\int \widehat f\,\overline{\widehat g}\,d\nu_i$ converging to the exact moments for every prescribed finite family of pole-free tests along the approximation. On each compact real interval $I$ free of zeros of $\xi(1/2+it)$, $|\widehat g_R|$ is bounded below for all sufficiently large $R$, uniformly on $I$. At fixed $R$ the limit of its squared norm is $Q(g_R,g_R)$. Taking the upper limit of $\nu_i(I)$ first, then $R\to\infty$ in (5), forces $\nu_i(I)\to0$. Any persistent positive mass there obstructs passage to the exact moments.

**Detection of individual nodes.** To check what the theta test can distinguish, let $\Xi(z)=\xi(1/2+iz)$ and let $z_0$ be a zero of order $m$. Replace $\Xi(z)$ by $\Xi(z)/(z-z_0)^m$. Its inverse Fourier kernel is
\[
i^m\int_{-\infty}^u e^{iz_0(u-v)}
       \frac{(u-v)^{m-1}}{(m-1)!}k(v)\,dv .
\]
The first $m$ modulated moments of $k$ vanish, so this is also minus the integral from $u$ to infinity. Use the integral on the nearer tail to retain double-exponential decay of the kernel and all fixed derivatives, including for nonreal $z_0$. Apply the same cutoff and $D_0$, then divide by $(z_0^2+1/4)\Xi^{(m)}(z_0)/m!\ne0$. The compact transforms tend to one at $z_0$ and zero at every other node, with convergence in the multiplicity-weighted squared sum by the strip estimate.

At a real node $\gamma$ these tests have limiting Weil norm squared $m_\gamma$. At a hypothetical nonreal conjugate pair the two tests instead have limiting Gram matrix $\bigl(\begin{smallmatrix}0&m\\m&0\end{smallmatrix}\bigr)$. Their difference has negative energy already at sufficiently large finite cutoff. Thus a construction concentrating only on real nodes would still have to exclude every such pair. No positivity input, simplicity assumption, or global spectral reality was used in these tests. The signed arithmetic upper bound and an exact positive Gram map remain open.
