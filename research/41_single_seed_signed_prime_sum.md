# The single-seed signed prime sum

**Verdict.** A one-sided bound of arbitrarily small exponential order for the seed in Log 40 would prove RH. The choice of upper or lower bound may depend on the exponent. I did not prove that bound or obtain the global operator. Three unconditional estimates locate the gap.

* For $x=e^A$ the Möbius sum can be restricted to $x e^{-\kappa\sqrt{\log x}}\le d\le e^2x$, for any fixed $\kappa>\sqrt{(\log 2)/2}$, with an error tending to zero even after taking absolute values in the discarded range. Within the retained range an exact choice of weight makes the total squarefree contribution $o(1)$ at the normalization of $S$. The difference of the two Möbius signs remains.
* The strongest pointwise upper estimate obtained here is $|S(A)|\ll\exp(A/2-cA^{3/4}/(\log A)^{1/4})$. The saving uses the dyadic seed and a classical unconditional zero-free region. Its exponential order is still $1/2$.
* Before inversion, convolution with a fixed, strictly positive theta kernel gives a **negative signed asymptotic** of order $e^{-5A/2}$. Nevertheless $S$ takes values above a fixed positive constant and below its negative in every sufficiently late interval $[A-H,A+H]$, $H=\tfrac12\log A+O(1)$. This rules out transferring the sign of this average to the summand.

## 1. The one-sided reduction

Use $\widehat f(z)=\int e^{-izu}f(u)\,du$ and $\mathcal L f(s)=\int_{\mathbb R}e^{-s u}f(u)\,du$ when the latter is bilateral. With $\operatorname{sinc}z=\sin(z)/z$ extended at zero, the seed has transforms

$$
P(z)=\widehat\phi(z)=\prod_{j\ge1}\operatorname{sinc}(2^{-j}z),\qquad
G(z)=(z^2+1/4)P(z),\qquad \Phi(s)=\mathcal LC(s)=G(-is)^2 .
$$

The sum of independent uniform variables has support in $[-1,1]$ by absolute convergence. Its characteristic function is $P$. The product converges locally uniformly since the errors from one are locally $O(4^{-j})$. Away from zeros of individual factors it is nonzero by the same summability. On the real axis any fixed number of the first factors give arbitrarily high polynomial decay. Fourier inversion therefore gives a smooth probability density, and $g=(-\partial_u^2+1/4)\phi$ and $C=g*\widetilde g$ are real even smooth functions, supported in $[-1,1]$ and $[-2,2]$. The real zeros of $P$ are the nonzero multiples of $2\pi$. The only nonreal zeros of $G$ are $\pm i/2$. In particular $\Phi$ has precisely double zeros at $\pm1/2$. [Arias de Reyna on the dyadic convolution](https://arxiv.org/abs/1702.05442)

The prime sum is smooth, locally finite and zero for $A<\log2-2$. Chebyshev's bound $\sum_{n\le y}\Lambda(n)\ll y$ gives $|S(A)|\ll e^{A/2}$ for large $A$. Absolute integration on $\Re s>1/2$ gives

$$
\mathcal L S(s)=-\Phi(s)\frac{\zeta'}{\zeta}(1/2+s).
\tag{1}
$$

Starting the integral at zero or any fixed $A_0$ only adds an entire function. At $s=1/2$ the multiplier cancels the zeta pole in the logarithmic derivative. There are no other positive real singularities since zeta has no positive real zero (use the alternating eta series on $(0,1)$). At every zero $\rho$ with $\Re\rho>1/2$ there is a genuine pole at $s=\rho-1/2$ with residue $-m_\rho\Phi(\rho-1/2)\ne0$. The multiplicity is unrestricted. Zeros on the other side are detected through functional-equation symmetry.

Fix $\varepsilon>0$. Suppose for some $\sigma_\varepsilon\in\{-1,1\}$ and some $C_\varepsilon,A_\varepsilon$ that $\sigma_\varepsilon S(A)\le C_\varepsilon e^{\varepsilon A}$ for **every** $A\ge A_\varepsilon$. Increase $A_\varepsilon$ to be positive. The tail $F=(C_\varepsilon e^{\varepsilon A}-\sigma_\varepsilon S(A))\mathbf1_{[A_\varepsilon,\infty)}$ is nonnegative. Its Laplace transform converges in an initial half-plane and continues meromorphically by (1). The added exponential contributes $C_\varepsilon e^{-(s-\varepsilon)A_\varepsilon}/(s-\varepsilon)$. Thus it is regular at every **real** $s>\varepsilon$.

A nonnegative tail with finite abscissa of convergence $b$ has a singularity at the real point $b$. Indeed, holomorphy there would give a Taylor disk centered just to its right at $b+h$, with radius greater than $h$. The coefficients of the expansion in $b+h-s$ are the nonnegative exponential moments divided by factorials. Monotone convergence would then give convergence at some $s<b$. Hence the abscissa here is at most $\varepsilon$ (including the possibility $-\infty$). The tail integral now gives a holomorphic function on the **entire half-plane** $\Re s>\varepsilon$. Subtracting the added exponential rules out the poles of (1) there. Taking any sequence $\varepsilon\downarrow0$ proves RH. The same argument at $\varepsilon=0$ proves the claim for an eventual constant upper or lower bound. Conversely RH and the explicit formula bound this fixed $S$ on both sides. [Log 40](40_signed_discrepancy_and_pole_free_tests.md) · [Weil form and conditional operator identification](39_global_operator_audit.md)

## 2. What has to cancel at $d\asymp x$

The exact weight, including its sign, is

$$
h(y)=y^{-1/2}C(-\log y),\quad j(y)=(\log y)h(y),\quad
W(y)=\sum_{n\ge1}(\log n)h(ny),\qquad
S(\log x)=x^{-1/2}\sum_d\mu(d)W(d/x).
\tag{2}
$$

Here $h,j$ are extended by zero outside $[e^{-2},e^2]$. The last identity is finite and follows by collecting $dn=m$ and using $\sum_{d\mid m}\mu(d)\log(m/d)=\Lambda(m)$. In particular $W(y)=y^{-1/2}V(-\log y)$ and $W=0$ for $y\ge e^2/2$. Mellin transformation with weight $y^{w-1}dy$ gives $\mathcal Mh(w)=F(w):=\Phi(w-1/2)$. Both $F(1)$ and $F'(1)$ vanish. These two moments remove the zero Poisson frequencies in the integer sums of $h$ and $j$.

**A cancellation available before separating the Möbius signs.** Put $J(y)=\sum_{n\ge1}j(ny)$ and $K(y)=W(y)-J(y)/2$. For $x>e^2$,

$$
\sum_d\mu(d)J(d/x)=j(1/x)=0,\qquad
S(\log x)=x^{-1/2}\sum_d\mu(d)K(d/x).
\tag{3}
$$

This uses $\sum_{d\mid m}\mu(d)=\mathbf1_{m=1}$. The Mellin transforms are
$\mathcal MW=-\zeta'F$ and $\mathcal MK=-\zeta'F-\zeta F'/2$. If $F(w)=b(w-1)^2+O((w-1)^3)$ at $1$, then $b>0$, $\int W=b$, and **$\int K=0$**. The new weight vanishes for $y\ge e^2$. Both weights extend smoothly and flatly at zero by Poisson summation, also after differentiation. Neither is identically zero. For $K$, writing $F=f^2$ with $f(w)=G(-i(w-1/2))$ gives $\mathcal MK=-f(\zeta f)'$, which cannot vanish identically since $\zeta f$ is nonconstant.

The zero integral has the following consequence at the normalization of $S$.

$$
x^{-1/2}\sum_d\mu(d)^2K(d/x)=o(1).
\tag{4}
$$

To prove it, let $U(t)=\sum_{n\ge1}K(nt)$. Poisson summation and $\int K=0$ make $U$ smooth and flat at zero, and $U=0$ for $t\ge e^2$. The identity $\mu(d)^2=\sum_{k^2\mid d}\mu(k)$ turns the left side into $Y^{-1}\sum_k\mu(k)U((k/Y)^2)$ with $Y=\sqrt x$. Partial summation against this fixed smooth weight gives $o(1)$ from the ordinary prime number theorem in the form $\sum_{k\le t}\mu(k)=o(t)$. This step requires no power saving for the Möbius function. For comparison the absolute envelope is

$$
x^{-1/2}\sum_d|\mu(d)|\,|K(d/x)|
\sim \frac{6}{\pi^2}\sqrt{x}\int |K(y)|\,dy .
$$

This follows by squarefree density and partial summation or continuous approximation. It holds with a strictly positive leading constant even on a fixed subinterval of $d/x$ where $K$ is nonzero. Thus (4) exploits a real cancellation. Replacing $\mu$ by $\mu^2$ **inside** the signed expression is not a one-sided majorization, because $K$ takes both signs.

**A range that may be discarded absolutely.** With $A=\log x$ and any $\kappa>\sqrt{(\log2)/2}$, put $D_x=x e^{-\kappa\sqrt A}$. For $W$ and for $K$ the contribution of $d<D_x$ to the normalized sum is $O_\kappa(e^{-c_\kappa A})$. Here $c_\kappa>0$.

Here are details of the cutoff estimate. Write $C=(-\partial^2+1/4)^2(\phi*\phi)$. To estimate its $m$-th derivative, put up to $m+4$ derivatives on distinct box factors, using both copies of the boxes in increasing order of $j$. The first derivative of the $j$-th box has total variation $2^j$. Young's inequality then gives $\log\|C^{(m)}\|_1\le(\log2)m^2/4+O(m+1)$. Differentiating $h$ on its compact support incurs at most $\exp(O(m\log(m+2)))$ in the coefficients, and the same holds for $j$. For instance its $m$ derivatives introduce $y^{-m}$ and the product of $m$ operators $\partial_v+k+1/2$, $v=-\log y$, $0\le k<m$. Integrate by parts $m=\lfloor2B/\log2\rfloor$ times in the Poisson sums at frequencies $2\pi k e^B$, summing $|k|^{-m}$ over $k\ne0$. From $W(y)=J(y)-(\log y)\sum_n h(ny)$ we obtain

$$
|W(e^{-B})|+|K(e^{-B})|
\ll\exp\!\big[-B^2/\log2+O(B\log(B+2))\big]\quad(B\to\infty).
$$

There are at most $xe^{-\kappa\sqrt A}$ discarded terms. Their normalized absolute sum is at most $\exp[(1/2-\kappa^2/\log2)A+O_\kappa(\sqrt A\log A)]$. A fixed cutoff $d<\delta x$ would not give this conclusion from flatness alone.

**First unproved inequality.** Equations (3)–(4) and the cutoff give

$$
S(\log x)=\frac{2}{\sqrt{x}}
\sum_{\substack{D_x\le d\le e^2x\\\mu(d)=+1}}K(d/x)+o(1)
=-\frac{2}{\sqrt{x}}
\sum_{\substack{D_x\le d\le e^2x\\\mu(d)=-1}}K(d/x)+o(1).
\tag{5}
$$

It suffices to prove that for each $\varepsilon>0$ **one fixed choice of sign for that exponent** bounds the first sum, multiplied by that sign, above by $C_\varepsilon x^{1/2+\varepsilon}$ for all sufficiently large $x$. All weights and both ends of the range in (5) are explicit. The calculation proves the smallness of the sum of the two squarefree classes in (4). It gives neither class's signed value separately. In particular all cancellation among fixed fractional subranges of $d/x$ inside (5) must still be allowed.

There is an obstruction to making this an absolute discard at **any fixed** $d<\delta x$, however small $\delta>0$. Both Mellin transforms at $w=-2m$ equal $-\zeta'(-2m)F(-2m)$. The zeta functional equation gives $|\zeta'(-2m)|=(2m)!\zeta(2m+1)/(2(2\pi)^{2m})$, while $F(-2m)$ grows at least polynomially since every real hyperbolic-sinc factor is at least one. If either weight vanished on $(0,\delta)$ its moments there would instead be bounded by $O_\delta(\delta^{-2m})$ on its remaining compact support. Thus $\int_0^\delta|K|>0$ and likewise for $W$. Squarefree density gives an absolute loss asymptotic to a positive multiple of $\sqrt x$ even on this small-$d$ range. This is why (5) has a moving lower endpoint.

## 3. A direct estimate for the original prime sum

The discrepancy in Log 39 is $D(v)=2(e^{v/2}-1)-\sum_{n\le e^v}\Lambda(n)/\sqrt n$. For $A>2$, integration by parts gives $\int_0^\infty D(v)C'(A-v)\,dv=-S(A)$ because $\Phi(1/2)=0$. The translated tests $T_{A/2}g\pm T_{-A/2}g$ put this correlation into the even and odd Weil forms with opposite signs. Taking positive and negative parts of the prime sum before pairing loses cancellation of a specific size. Write $C_\pm=\max(\pm C,0)$. The ordinary prime number theorem against either compact continuous weight gives, for $x=e^A$,

$$
\sum_{n\ge2}\frac{\Lambda(n)}{\sqrt n}C_\pm(A-\log n)
\sim c_C\sqrt x,\qquad
c_C=\int e^{-v/2}C_+(v)\,dv=\int e^{-v/2}C_-(v)\,dv>0.
$$

The equality follows from the same pole moment, and positivity follows from $C(0)=\|g\|_2^2>0$. Thus the direct upper and lower envelopes each retain a main term of order $\sqrt x$.

For $A>2$ the unconditional explicit formula for the translation correlation in Log 40 gives

$$
S(A)=-\sum_{\rho\ {\rm distinct}}m_\rho\Phi(\rho-1/2)
             e^{(\rho-1/2)A}+O_g(e^{-5A/2}).
\tag{6}
$$

Either sign convention for the translation yields this expression after pairing $\rho$ with $1-\rho$. The error is the archimedean tail from the positive lag $A$. Its leading $e^{-A/2}$ term is zero by the pole moment. All nontrivial zeros are retained, including possible off-line ones.

For $z=t+iu$, $|u|\le1/2$, write $Y=\log |t|$ for large $|t|$. Use the denominators of the first $\lfloor Y/\log2\rfloor$ sinc factors and the integral bound $|\operatorname{sinc}z|\le e^{|\Im z|}$ for the rest. This gives $|P(z)|\le \exp(-Y^2/(2\log2)+O(Y))$. Hence the zero weights in (6) are at most $\exp(-Y^2/\log2+O(Y))$. The zero count with multiplicity $N(T)=O(T\log T)$ implies that their absolute sum above $e^Y$ is $O(e^{-c_1Y^2})$. This decay in $\log |t|$ is specific to the dyadic product. Even on the real axis its quadratic exponent cannot be improved uniformly by estimating its sines more carefully. Indeed at $t=(2\pi/3)2^N$ their first $N$ numerators have absolute value $\sqrt3/2$.

For zeros below $e^Y$ use the proved Vinogradov–Korobov region $1-\Re\rho\gg Y^{-2/3}(\log Y)^{-1/3}$, absorbing the finitely many small ordinates by the classical absence of zeros on $\Re s=1$. Splitting (6) at this height gives

$$
|S(A)|\ll e^{A/2}\left[
e^{-c_2 A/(Y^{2/3}(\log Y)^{1/3})}+e^{-c_1Y^2}\right].
$$

Taking $Y=A^{3/8}(\log A)^{-1/8}$ gives the pointwise estimate in the verdict. Summing absolute values discards the phases $e^{iA\Im\rho}\Phi(\rho-1/2)$. Even an extremely small nonzero weight at a fixed off-line zero does not suppress its exponential in $A$ forever. The zero-free region used here narrows towards $\Re s=1$ with height. [Mossinghoff, Trudgian and Yang, Theorem 1.1](https://arxiv.org/abs/2212.06867)

## 4. A signed average before inversion, and why it cannot be unsmoothed

Let $B_{\mathbb N}=\sum_{n\ge1}n^{-1/2}\delta_{\log n}$, so the divisor identity says $B_{\mathbb N}*S=V$. Define

$$
\ell(v)=e^{-v/2}(4y^2-6y)e^{-y},\qquad y=\pi e^{-2v},\qquad
k=B_{\mathbb N}*\ell .
$$

Its bilateral transform is $\mathcal L k(s)=\xi(1/2+s)$, where $\xi(w)=w(w-1)\pi^{-w/2}\Gamma(w/2)\zeta(w)/2$. This follows first on $\Re s>1/2$ by the gamma integral. The Gaussian Poisson identity makes $k$ even. Explicitly, for $q(v)=\sum_{n\ge1}e^{-\pi n^2e^{2v}}$, one has $k(-v)=e^{v/2}(q''+q')(v)$. Differentiating $q(v)=e^{-v}q(-v)+(e^{-v}-1)/2$ gives $k(v)=k(-v)$. For $v\ge0$ every term in $k(-v)$ is positive since $\pi n^2e^{2v}>3/2$. It follows that $k>0$ and

$$
k(v)\sim 4\pi^2 e^{9|v|/2}\exp(-\pi e^{2|v|}).
$$

Associativity in the half-plane of absolute convergence gives $k*S=\ell*V$. Thus this averaging retains the integer-divisor cancellation before any use of $\mu$. The bound $|(4y^2-6y)e^{-y}+6y|\le10y^2$ gives $\ell(v)=-6\pi e^{-5v/2}+O(e^{-9v/2})$. The exponential moments of $V$ exist at all real arguments by its left support and rapid right decay. Its bilateral transform is $-\zeta'(1/2+s)\Phi(s)$ by continuation of the absolutely convergent identity. Using $\zeta'(-2)=-\zeta(3)/(4\pi^2)$ gives the signed asymptotic

$$
(k*S)(A)=-\Phi(-5/2)\xi(3)e^{-5A/2}+O_g(e^{-9A/2}).
\tag{7}
$$

In particular this positive-kernel average is strictly negative at all sufficiently large $A$. Two tests show exactly what fails in trying to turn (7) into a pointwise one-sided bound.

**The actual sum has substantial excursions of both signs.** Choose the verified critical-line zero $\rho_0=1/2+i\gamma_0$ with $14.13<\gamma_0<14.14$, and write $m$ for its multiplicity. This finite input gives $G(\gamma_0)\ne0$ since $\gamma_0\notin2\pi\mathbb Z$. Define $k_0$ by $\mathcal L k_0(s)=\xi(1/2+s)/(s-i\gamma_0)^m$. In physical space it is

$$
k_0(u)=\int_{-\infty}^u e^{i\gamma_0(u-v)}
       \frac{(u-v)^{m-1}}{(m-1)!}\,k(v)\,dv .
$$

The first $m$ modulated moments of $k$ vanish by the order of the zero. Thus the same expression is the negative of the integral from $u$ to $\infty$, using the same polynomial. At either end use the tail on that side. The displayed double-exponential asymptotic gives $|k_0(u)|\le C_0 k(u)$. Indeed for large $r=|u|$, $k(r+t)/k(r)\ll\exp(9t/2-2\pi e^{2r}t)$ for $t\ge0$, and $k$ has a positive minimum on compact intervals.

Multiplying (1) by $\mathcal Lk_0$ cancels every nontrivial log-derivative pole except the one at $i\gamma_0$. Shift the bilateral inversion line to $\Re s=-2$. To justify the shift, the numerator $\xi(w)\zeta'(w)/\zeta(w)$ is explicitly $w(w-1)\pi^{-w/2}\Gamma(w/2)\zeta'(w)/2$, $w=1/2+s$. The seed cancels the pole at $w=1$, $w=0$ is removable, and the next gamma singularity is at $w=-2$. Gamma decay and polynomial growth of $\zeta'$ on bounded vertical strips control the shift. The resulting residue gives

$$
(k_0*S)(A)=d\,e^{i\gamma_0 A}+O_g(e^{-2A}),\qquad
d=-m\,G(\gamma_0)^2\,\xi^{(m)}(\rho_0)/m!\ne0 .
$$

Thus $k*|S|\ge |d|/(2C_0)$ for all large $A$, whereas $k*S$ tends to zero by (7). Both $k*S_+$ and $k*S_-$ are bounded below by a fixed positive constant, with $S_\pm=\max(\pm S,0)$. Taking $H=\tfrac12\log A+C$ for a sufficiently large fixed $C$ restricts these convolutions to $|u|\le H$ with $o(1)$ error, by integrating the above tail of $k(u)$ against $O(e^{(A+|u|)/2})$. Since $\int k<\infty$, there is a $b>0$ such that every $[A-H,A+H]$ contains a point with $S>b$ and one with $S<-b$, hence a zero as well. This is a signed conclusion for the specified seed and the true primes. It is compatible with the requested one-sided *growth* bound. [First zero data](https://www.lmfdb.org/zeros/zeta/) · [Platt and Trudgian's finite verification](https://arxiv.org/abs/2004.09765)

**Narrower positive convolutions cannot retain this exact cancellation and approach point evaluation.** Any positive unit-mass filter $p$ retaining the zero at $i\gamma_0$ has $\int \cos(\gamma_0u)\,dp=0$, and therefore $1\le(\gamma_0^2/2)\int u^2\,dp(u)$. More directly, its characteristic function is zero at $\gamma_0$, whereas an approximate identity must converge there to one. Thus the positive filters which enforce this cancellation cannot themselves recover $S(A)$ by narrowing their support.

The proof uses ordinary PNT for (4), an unconditional zero-free region for the pointwise estimate, and one certified on-line ordinate for the oscillation result. None controls the separate signed parity sum in (5) at order $x^{1/2+\varepsilon}$. That estimate, with one choice of side for each exponent, is the first missing arithmetic input for the global operator.
