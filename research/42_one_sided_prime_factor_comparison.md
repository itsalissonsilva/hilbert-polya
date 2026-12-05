# A one-sided comparison by largest prime factor

**No bound proved.** For Log 41’s exact weight, splitting at the prime factor cutoff $e\sqrt x$ gives $T(x)=U(x)-V(x)$. Both signed sums have the same negative leading term $-c_K x/(\log x)^3$, with $c_K>0$ computed below. Thus discarding the favorable term costs asymptotically $c_K x/(\log x)^3$ for **either** choice of side. Subtracting any fixed number of common logarithmic terms still leaves a cost larger than $x^{1-\delta}$ for every fixed $\delta>0$. This is an obstruction to the proposed comparison. The requested power bound and the global operator remain open.

## The comparison

Use $h(y)=y^{-1/2}C(-\log y)$ and the exact weight

$$
K(y)=\tfrac12\sum_{n\ge1}\log(n/y)\,h(ny).
$$

It is smooth and flat at zero, and vanishes for $y\ge e^2$. Write $L=\log x$, $z=e\sqrt x$, and $P_z=\prod_{p\le z}p$. Define

$$
H(y)=\sum_{a\ge1}\mu(a)K(ay),\qquad
U(x)=\sum_{a\mid P_z}\mu(a)K(a/x),\qquad
V(x)=\sum_{z<p\le e^2x}H(p/x).
$$

Every squarefree $d$ in the support either divides $P_z$ or contains exactly one prime $p>z$. In the latter case $d=pa$ with $a\le e^2x/p<z$, so $\mu(d)=-\mu(a)$. This proves the exact identity

$$
T(x)=U(x)-V(x). \tag{1}
$$

For a real common term $D=D(x)$ and $[v]_+=\max(v,0)$, the proposed one-sided bound is

$$
\sigma T(x)\le E_{\sigma,D}(x)
=[\sigma(U(x)-D)]_++[-\sigma(V(x)-D)]_+ . \tag{2}
$$

The comparison keeps all Möbius signs inside $U$ and inside each cofactor sum $H(p/x)$. It also sums over the primes in $V$ **before** taking a positive part. With a choice of side, an entire residual sum can therefore be discarded whenever its sign helps. The arithmetic input for testing (2) is the unconditional quantitative prime number theorem. For every fixed $m$, it gives $\psi(t)-t=O_m(t/(\log t)^m)$ and $\pi(t)-\operatorname{li}(t)=O_m(t/(\log t)^m)$. The proof below uses these estimates only at fixed $m$. [Johnston and Yang, *Some explicit estimates for the error term in the prime number theorem*](https://arxiv.org/abs/2204.01980)

## The first surviving moment has a strict sign

Let $M_j=\int_0^{e^2}H(y)(\log y)^j\,dy$. These moments converge absolutely. Indeed $H(1/t)=T(t)$, and for $t>e^2$ the divisor identities $\mu*1=\mathbf1_{\{1\}}$ and $\mu*\log=\Lambda$ give $T(t)=\sum_n\Lambda(n)h(n/t)$. The seed's pole moment gives $\int h=0$. Partial summation of $\psi(t)-t$ against the smooth weight $h$, supported on $[e^{-2},e^2]$, now gives

$$
H(1/t)=O_m\!\left(t/(\log t)^m\right)
\quad\text{for every fixed }m. \tag{3}
$$

For $\Re w>1$, absolute summation and Log 41’s identity give

$$
\mathcal MH(w)=\frac{\mathcal MK(w)}{\zeta(w)}
=-\frac{f(w)(\zeta f)'(w)}{\zeta(w)},\qquad
f(w)=w(1-w)Q(w-\tfrac12),\qquad Q(s)=\int e^{-su}\phi(u)\,du .
\tag{4}
$$

The right side is analytic at $1$. Equation (3) justifies taking each derivative from the right under the integral, giving $M_j=(\mathcal MH)^{(j)}(1)$. Put $a=Q(1/2)$ and $a'=Q'(1/2)$. The even, nondegenerate probability density $\phi$ gives $a>0$ and $a'=\int u\sinh(u/2)\phi(u)\,du>0$. With $\gamma$ Euler’s constant and $v=w-1$,

$$
f(1+v)=-av-(a+a')v^2+O(v^3),\qquad
(\zeta f)(1+v)=-a-\big((1+\gamma)a+a'\big)v+O(v^2).
$$

Substitution into (4) yields

$$
M_0=M_1=0,\qquad M_2=-c_K,\qquad
c_K=2a\big((1+\gamma)a+a'\big)>0. \tag{5}
$$

This coefficient uses the seed itself. The zero integral of $K$ alone would give no strict sign for $M_2$. [Log 41, section 2](41_single_seed_signed_prime_sum.md)

## The cost on each side

For every fixed integer $N\ge0$, the signed prime sum in (1) satisfies

$$
V(x)=x\sum_{j=0}^N\frac{(-1)^jM_j}{L^{j+1}}
          +O_N\!\left(\frac{x}{L^{N+2}}\right). \tag{6}
$$

To see this, boundedness of $K,K'$ and their upper support give $|H(y)|\ll y^{-1}$ and $|H'(y)|\ll y^{-2}$ for $0<y\le e^2$. For the derivative, sum $a\|K'\|_\infty$ over $a\le e^2/y$. Stieltjes partial summation against $\pi(t)-\operatorname{li}(t)$ on $[z,e^2x]$ therefore gives

$$
V(x)=x\int_{z/x}^{e^2}\frac{H(y)}{L+\log y}\,dy+O_m(x L^{1-m}).
$$

Here $\log t\ge L/2$, the endpoint errors are $O_m(xL^{-m})$, and the integral error is bounded by $O_m(xL^{-m})\int_z^{e^2x}dt/t$. In the main integral $L+\log y\ge L/2$. Expanding its reciprocal through $j=N$ gives an integrated remainder bounded by $2xL^{-N-2}\int|H(y)||\log y|^{N+1}dy$. Restoring the range $0<y<z/x$ to each moment costs an arbitrarily high inverse power of $L$ by (3). Choosing $m\ge N+3$ proves (6).

Since $U=V+T$, equation (3) gives the very same expansion for $U$. In particular,

$$
U(x)=-c_K\frac{x}{L^3}+O(x/L^4),\qquad
V(x)=-c_K\frac{x}{L^3}+O(x/L^4). \tag{7}
$$

For all sufficiently large $x$, keeping the favorable sign in (2) at $D=0$ gives $E_{+,0}=-V$ and $E_{-,0}=-U$. Both majorants, and their respective excesses over $\sigma T$, are asymptotic to $c_Kx/L^3$. In particular the proposed estimate $E_{\sigma,0}=O(x^{1-\delta})$ is false for each side and every fixed $\delta>0$.

The same test allows subtraction of the common terms just computed. Take $D_N=x\sum_{j=0}^N(-1)^jM_j/L^{j+1}$ and let $k>N$ be the first index with $M_k\ne0$. Such a $k$ always exists. Otherwise (4) would agree near $1$ with a polynomial, hence throughout $\Re w>1$ by analytic continuation. On the line $w=2+it$, the defining Mellin integral tends to zero as $|t|\to\infty$ by the Riemann–Lebesgue lemma. A polynomial with this property is zero, contradicting (5). Applying (6) at index $k$ shows that $U-D_N$ and $V-D_N$ have the same sign for all sufficiently large $x$, and that

$$
E_{+,D_N}(x)\sim E_{-,D_N}(x)\sim |M_k|\frac{x}{L^{k+1}}. \tag{8}
$$

Thus every fixed-order subtraction still loses more than any fixed power saving when the two residual sums are bounded by their signs separately. All remainder constants here depend on the fixed order. Equation (8) makes no assertion for an order growing with $x$.

## Consequence for the operator

For $0<\delta\le1/2$, a genuine eventual bound $\sigma T(x)\le Cx^{1-\delta}$ would give $\sigma S(A)\le C e^{(1/2-\delta)A}$. Log 41’s nonnegative-tail Laplace argument would exclude every nontrivial zero with $\Re\rho>1-\delta$ at every height. Reflection also excludes $\Re\rho<\delta$. The boundary lines are included in the remaining strip. The quantitative prime number theorem used above requires no such fixed strip.

The obstruction occurs at (2). For this exact factorization, passing from the difference of the two signed sums to their separate favorable signs throws away a common contribution whose size and sign are given by (7), even after the Möbius cancellations within each sum. Equation (8) rules out repairing that step by matching finitely many logarithmic terms. A power saving for their difference remains unproved.
