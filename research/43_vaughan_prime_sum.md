# Vaughan’s identity on the single-seed prime sum

**Mechanism and verdict.** Apply Vaughan’s identity directly to the prime sum and sum the signed Möbius coefficients against the seed before taking a bound. This gives an error $O_B(x^{-B})$ for every fixed $B>0$ on the Type I terms and on a range of the Type II term. I did not obtain a power saving for the full $T$. On the remaining range, bounding the signed prime sums separately for each outer divisor requires a wider zero-free strip for the usual balanced cutoffs. For a second choice of cutoffs in the same identity, the proposed one-sided majorant provably admits **no** fixed power saving. Both conclusions concern the actual arithmetic coefficients.

## What can be summed jointly

For $x>e^2$, the exact weight of Log 41 gives $T(x)=\sum_n\Lambda(n)h(n/x)$, where $h(y)=y^{-1/2}C(-\log y)$ is supported on $[e^{-2},e^2]$. Write $j(y)=(\log y)h(y)$. The seed gives $\int h=\int j=0$. We use two choices for the scale $q=q(x)$,

$$
q=x^{2/3}\quad\text{or}\quad q=\exp((\log x)^{2/3}),
\qquad D=x/q,\qquad Z=\sqrt q.
$$

The first choice gives the usual balanced cutoffs $D=Z=x^{1/3}$. The second tests whether an estimate at much smaller prime arguments can be used separately for each cofactor. The dyadic seed allows both choices.

The new arithmetic input is the truncated convolution in Vaughan’s identity. Let $\mathbf1$ be the constant arithmetic function, $\epsilon$ the unit for Dirichlet convolution, and $b_D=\mathbf1*\mu_{>D}=\epsilon-\mathbf1*\mu_{\le D}$. Subscripts on arithmetic functions restrict their integer argument. Then

$$
\Lambda=\Lambda_{\le Z}+\mu_{\le D}*\log
       -\mu_{\le D}*\mathbf1*\Lambda_{\le Z}
       +b_D*\Lambda_{>Z}. \tag{1}
$$

Expanding $b_D$ proves (1) from $\mathbf1*\Lambda=\log$ and $\mathbf1*\mu=\epsilon$. [Montgomery and Vaughan, section 17.1](https://personal.science.psu.edu/rcv4/571s25/montgomery-vaughanII.pdf)

**Lemma 1.** For either choice of $q$, and any fixed $1/2<a<1$ and $B>0$,

$$
T(x)=\sum_{m>q^a}\Lambda(m)\sum_{r>D}b_D(r)h(mr/x)
       +O_{a,B}(x^{-B}). \tag{2}
$$

To prove it, the dyadic derivative estimate gives $\|p^{(k)}\|_1\le \exp(C(k+1)^2)$ for $p=h,j$. This follows by assigning derivatives of the autocorrelation to distinct uniform-box factors, followed by the change of variable $u=-\log y$ on compact support. Poisson summation and the zero integral give $\sum_{\ell\ge1}p(\ell/t)\ll t^{1-k}\exp(C(k+1)^2)$ for $t\ge2$, $k\ge2$. Choosing $k$ a sufficiently small fixed multiple of $\log t$, rounded down at large $t$, gives $O(\exp(-c(\log t)^2))$. [Log 41, section 2](41_single_seed_signed_prime_sum.md)

In (1), $\Lambda_{\le Z}$ misses the support for large $x$. The free sums from $\mu_{\le D}*\log$ use $t=x/d\ge q$ and weights $(\log t)h+j$. Those from the third term use $t=x/(dm)\ge\sqrt q$. In both cases the Poisson bound absorbs the polynomial number and size of the other factors, since $(\log q)^2/\log x\to\infty$.

There is also cancellation *within* the last term. For $Z<m\le q^a$ sum first over the whole outer divisor variable,

$$
\sum_r b_D(r)h(mr/x)
=h(m/x)-\sum_{d\le D}\mu(d)\sum_{\ell\ge1}h(dm\ell/x).
$$

The first term vanishes. Every free sum now has $t=x/(dm)\ge q^{1-a}$, so the same bound survives summation over $d,m$. This proves (2). At balanced cutoffs it removes the entire range $m\le x^{2/3-\eta}$ for each fixed $0<\eta<1/6$. Support bounds the remaining prime variable by $e^2q$.

## The first one-sided estimate that fails

In (2), sum the actual primes first for each $r$, then take the positive part of the resulting row with a fixed sign $\sigma$. This gives a one-sided majorant for $\sigma T$ up to the error in (2). The single band $D<r<2D$ already decides how strong that comparison can be. In this band the only divisor of $r$ bigger than $D$ is $r$ itself, so $b_D(r)=\mu(r)$. Also, every contributing $m$ satisfies $m\ge e^{-2}q/2>q^a$ for large $x$. Thus the contribution of this band to the majorant is **exactly**

$$
E_\sigma(x)=\sum_{D<r<2D}[\sigma\mu(r)T(x/r)]_+,\qquad [u]_+=\max(u,0). \tag{3}
$$

The inner prime sum uses both signs of $h$ and its full support. Its continuous prime-density main term is zero. The loss tested here occurs only when passing from one outer divisor to the next.

**Lemma 2.** If $E_\sigma(x)\ll xq(x)^{-\lambda}$ for one fixed $\sigma$, some $\lambda>0$, and all sufficiently large real $x$, the Mellin integral of $T$ converges absolutely on $\Re w>1-\lambda$.

To prove it, put $Q=q(X)$ and $D_X=X/Q$. For $X\le x\le 3X/2$, every integer $r\in[8D_X/5,17D_X/10]$ lies in $(D(x),2D(x))$, since $D_X\le D(x)\le 3D_X/2$. As $x$ traverses this interval, $x/r$ traverses an interval containing the common interval $I_Q=[5Q/8,15Q/17]$. The ordinary prime number theorem in the form $\sum_{r\le y}\mu(r)=o(y)$ and the positive density of squarefree integers give

$$
\sum_{\substack{8D_X/5\le r\le17D_X/10\\\mu(r)=+1}}r\gg D_X^2,\qquad
\sum_{\substack{8D_X/5\le r\le17D_X/10\\\mu(r)=-1}}r\gg D_X^2 .
$$

For each such $r$, change variables $t=x/r$ in the nonnegative integral of its row. One Möbius class contributes $[T(t)]_+$ and the other $[-T(t)]_+$, whichever sign $\sigma$ was chosen. Consequently

$$
\int_X^{3X/2} E_\sigma(x)\,dx
    \gg D_X^2\int_{I_Q}|T(t)|\,dt . \tag{4}
$$

The hypothesized upper bound makes the left side $O(X^2Q^{-\lambda})$. Hence $\int_{I_Q}|T(t)|dt\ll Q^{2-\lambda}$ for every sufficiently large $Q$, because either choice of $q(X)$ runs continuously through all sufficiently large values. Cover the tail by consecutive geometrically scaled copies of $I_Q$ and sum their contributions to $\int |T(t)|t^{-\Re w-1}dt$. This proves the lemma.

## Size of the obstruction

Initially on $\Re w>1$, the Mellin transform of the prime sum equals $-f(w)^2\zeta'(w)/\zeta(w)$, where $f(w)=w(1-w)\int e^{-(w-1/2)u}\phi(u)\,du$. For $T$ itself there is an entire correction from bounded $t$, since the prime formula holds for $t>e^2$ and both sums vanish near zero. Every zeta zero to the right of the critical line gives a genuine pole. Even the trivial zero at $w=-2$ gives a pole, since $f(-2)\ne0$.

* **Subpower prime scale.** Take $q=\exp((\log x)^{2/3})$. If $E_\sigma(x)\ll x^{1-\delta}$ for any $\delta>0$, then $E_\sigma(x)\ll xq^{-4}$. Lemma 2 would give holomorphy on $\Re w>-3$, contradicting the pole at $-2$. This disproves the row estimate for each fixed sign and every fixed $\delta>0$. The contradiction needs no information about nontrivial zeros.
* **Balanced cutoffs.** Take $q=x^{2/3}$. The same row estimate would give $\lambda=3\delta/2$. For $0<\delta\le1/3$ it therefore requires the zero-free half-plane $\Re\rho>1-3\delta/2$. For $\delta>1/3$ it contradicts the known critical-line pole at the first ordinate, which the seed detects. In comparison, a bound on the original signed $T$ only demands exclusion on $\Re\rho>1-\delta$ for $0<\delta\le1/2$. [Log 41, sections 1 and 4](41_single_seed_signed_prime_sum.md)

There is a quantitative lower bound at the endpoint. For each fixed sign and for either choice of $q$, there are a constant $c_\sigma>0$ and arbitrarily large $x$ with

$$
E_\sigma(x)\ge c_\sigma\,x/\sqrt{q(x)} . \tag{5}
$$

Indeed, let $w_0=\beta+i\gamma$ be any simple pole of the Mellin transform of $T$ with nonzero residue. If $E_\sigma=o(xq^{\beta-1})$, (4) gives $\int_{I_Q}|T(t)|\,dt=o(Q^{1+\beta})$. The same geometric covering gives absolute Mellin convergence for $\Re w>\beta$. Moreover,

$$
\lim_{s\downarrow0}s\int_1^\infty |T(t)|\,t^{-1-\beta-s}\,dt=0 .
$$

For this last assertion, take the coefficient in the little-$o$ bound smaller than any fixed $\varepsilon$ on a tail. The geometrically scaled integrals there sum to $O(\varepsilon/s)$ uniformly as $s\downarrow0$, while the initial finite integral stays bounded. This contradicts the nonzero limit of $s\,\mathcal MT(w_0+s)$, where $\mathcal MT(w)=\int_0^\infty T(t)t^{-w-1}\,dt$. Use $\beta=1/2$ and the verified first ordinate for (5). It lies between $14.13$ and $14.14$, outside the seed's zero set $2\pi\mathbb Z$ on that line, so the pole of the logarithmic derivative survives at any multiplicity. The same proof with $w_0=-2$ gives the weaker lower bound $c_\sigma x/q^3$ without any finite-height zero data. [Log 41, section 4](41_single_seed_signed_prime_sum.md) · [Platt and Trudgian’s finite verification](https://arxiv.org/abs/2004.09765)

The comparison fails on a band that survives the joint cancellation in (2). Estimating the prime sum at the smaller argument $x/r$ and then taking each favorable sign separately necessarily measures both signs of that prime sum through (4). The cancellation between different divisors in the remaining signed sum is unproved. No fixed power saving for $T$, zero-free strip, or global dilation generator follows from this attempt.
