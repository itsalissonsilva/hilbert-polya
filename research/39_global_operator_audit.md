# Global audit of the Hilbert–Pólya dilation program

**Verdict.** The unconditional global operator has not been obtained. The fixed-test limit in Theorems 18 and 21 is valid in both parities. Its required sign is exactly the sign of the original Weil form on arbitrary fixed supports. The finite certificates reach total support length $\log 11$ for that form. The larger-window certificates concern different forms.

**A proposed route can be closed out.** For the true primes and the Kaiser schedule of Log 38, the least coefficient of the proposed boundary weight satisfies $\gamma_X/\sqrt X\to\infty$ in **each** parity. The proof below constructs smooth, exactly pole-orthogonal bulk tests. Their negative energy in the modified form tends to zero at a computable rate, while their weighted mass tends to zero much faster. The original Weil form is positive on these same tests for all sufficiently large windows. This eliminates the boundary-weighted strategy on this schedule and leaves the fixed-test strategy open.

**Shortest remaining target.** Put $D_0=-\partial_u^2+1/4$. It suffices to prove the single unmodified prime-jump inequality (5) below for $g=D_0h$, $h\in C_c^\infty(\mathbb R)$, in both parities. Such tests cancel the pole exactly. The proof that they suffice uses the full explicit formula and appears in the last section. It requires neither a cutoff nor a limiting identification of finite eigenvectors.

## The form and the dependency chain

Write $\mathcal D=C_c^\infty(\mathbb R;\mathbb C)$, $T_vf(u)=f(u-v)$, $F(z)=\int f(u)e^{-izu}\,du$, $\widetilde g(u)=\overline{g(-u)}$, and $C_{fg}=f*\widetilde g$. The inner product is linear in its first argument. For support in $[-L,L]$ put $X=e^{2L}$, $a_n=\Lambda(n)/\sqrt n$, $P_L(t)=2\sum_{n<X}a_n\cos(t\log n)$, and $A_L=P_L(0)$. The explicit formula in these conventions is

$$
\begin{aligned}
Q(f,g)&=F(i/2)\overline{G(-i/2)}+F(-i/2)\overline{G(i/2)}
 +\int_{\mathbb R}(\Omega(t)-P_L(t))F(t)\overline{G(t)}\,\frac{dt}{2\pi}\\
&=\sum_{\rho\ {\rm distinct}}m_\rho F(z_\rho)\overline{G(\bar z_\rho)},\qquad
z_\rho=(\rho-1/2)/i,\qquad
\Omega(t)=\Re\psi(1/4+it/2)-\log\pi .
\tag{1}
\end{aligned}
$$

The two expressions for the prime part are equivalent since $\widehat C_{fg}(t)=F(t)\overline{G(t)}$ on the real axis. A translate through $2L$ has zero overlap, even when $X$ is a prime power. The pole kernel $2\cosh((u-v)/2)$ gives $+2p_e\otimes p_e$ on even functions and $-2p_o\otimes p_o$ on odd functions, with $p_e=\cosh(u/2)$ and $p_o=\sinh(u/2)$ restricted to the window. Reflection commutes with the form, also for complex tests. Log 29 §1.1 pairs the second factor with $z_{\bar\rho}=-\bar z_\rho$. The correct argument is $\bar z_\rho=z_{1-\bar\rho}$. Using the printed argument would give the wrong sign on real odd tests even for a critical-line zero. [Log 29](29_audited_log8_log9_mollified_positivity_and_scaling_obstructions.md) · [Suzuki on the global Weil form](https://arxiv.org/abs/2301.00421)

The uncapped form has finite energy on zero extensions with $\int\log(2+|t|)|F(t)|^2\,dt<\infty$. On the rest of window $L^2$, its semibounded diagonal can be read as an extended form. An unrestricted finite sesquilinear identity on all of $L^2$ would be erroneous. Capping the archimedean multiplier gives a bounded operator at each $X$. In Theorem 21, $H^s_0$ is the closure in the **whole-line, zero-extension norm** specified there. Projections onto the pole complement need not preserve this Sobolev space.

| Dependency | Verdict and scope |
|---|---|
| Theorem 6 | **Conditional.** A common exhaustion lower bound for the same $Q$ implies global positivity by testing each fixed $f$. Positivity gives spectral reality, density and the Stone generator by the argument in the last section. |
| Lemma 14 | **Proved.** Unmodified prime terms stabilize on fixed supports. Lattice leakage at low frequencies and rapid decay of a fixed test at high frequencies give convergence for the stated polynomial-credit remainders and for the capped and uncapped credit-free forms. This gives no lower bound on their moving unit spheres. |
| Theorem 18, parts 1–3 | **Proved** with the projection estimates below. Fixed-test removal of the pole uses cancellation of its prime and pole interactions. The separate terms can have order one after projection. |
| Theorem 20, part 1 | **Proved.** Vanishing of the negative spectral contribution on each projected fixed test suffices. Positivity of the limiting full form allows cancellation with its positive part and requires less. |
| Theorems 15, 18(4), 20(2) | **Proved after repair** as barriers for templates valid throughout $\mathcal M_\theta$. The printed argument assumes an unproved power error for the true primes. The repair below also works for positive measures and arbitrary prescribed finite prime data. |
| Theorem 21 and Corollary 21.1 | **Proved** in the specified $H^s_0$ norm for $s>1/4$. The local full-form lower bound on a common exhaustion is equivalent to $Q_R\ge0$. The certified range is $2R\le\log 11$. No strict hierarchy between the proposed uniform and boundary-weighted bounds follows from this theorem. |

### Verification of the fixed-test estimates

Use $\delta=1/2$, $h_t=4\pi$, $\beta=\log X+10$, $M=\lceil X/4\rceil+5$, $T_0=Mh_t$, $T_\infty=2T_0$. Let $\chi$ be the real even Kaiser window of width $\delta$, with $\delta\|\chi\|_2^2=1$. Set $W=\sum_{|m|<M}|\widehat\chi(t-mh_t)|^2$ and $\Omega_c=\min(\Omega,\Omega(T_\infty))$. The capped pole-free form $H_X$ has symbol $\Omega_c-WP_L$ compressed to $[-L,L]$. Write $q_X$ for $H_X$ with its parity pole term restored, $h=p/\|p\|_2$, $\Pi=I-h\otimes h$, and $B^0=\Pi H_X\Pi$ on the complement. The omitted lattice sum on $|t|\le T_0/2$ satisfies

$$
0\le 1-W(t)\le \ell_X\ll \beta^{3/2} e^{-2\beta}/T_0 ,
\qquad 0\le W\le1 .
\tag{2}
$$

This follows by summing the squared Kaiser tail over a lattice of spacing $\pi$ in $\delta t/2$. With $A_L\ll\sqrt X$ it controls the low part of Lemma 14. On the high part use $\widehat f(t)=O_{f,k}((1+|t|)^{-k})$ with $k$ chosen for the polynomial credits and $T_0\gg X^\alpha$. Keep $\log(2+|t|)$ in the archimedean tail. The sufficient log coefficient $(\max(A,1/2)+1)/2$ equals $3/4$ at credit exponent $A=1/2$. The larger schedule actually used also suffices. [Log 32](32_lattice_stopband_bound_and_X32_certified_band.md) · [Log 34](34_fixed_test_convergence_and_hingeB_barrier.md)

Here is a short verification of the convolution identity, including the signs. Set $\epsilon=+1$ for even, $-1$ for odd, $p=(e^{u/2}+\epsilon e^{-u/2})/2$ on the window, $y_\pm=e^{L\pm u}$, $S(y)=\sum_{n\le y}\Lambda(n)/n$, and $E(y)=y-\psi(y)$ where $\psi(y)=\sum_{n\le y}\Lambda(n)$ in this expression. With $K(u)=2\cosh(u/2)$, one has almost everywhere

$$
2[(K-P_L)*p](u)= e^{u/2}\{E(y_-)+2L-\epsilon e^{-L}-S(y_+)\}
 +\epsilon e^{-u/2}\{E(y_+)+2L-\epsilon e^{-L}-S(y_-)\}.
\tag{3}
$$

Here $P_L$ in a convolution denotes its physical translation measure. Expand each translated exponential. The two resulting sums are $\psi(y_\mp)$ and $S(y_\pm)$, and $K*p=2\epsilon\|p\|^2p$, $\|p\|^2=\sinh L+\epsilon L$. Endpoint representatives only change a null set. On $[-R,R]$, classical PNT and $S(y)=\log y+O(1)$ bound (3) by $O_R(e^Le^{-c\sqrt L}+L)$. For its unnormalized diagonal pairing with $p$, symmetry reduces integration to $0<u<L$. The small-argument error is bounded by $Ce^L\int_0^L e^{-v}|E(e^v)|\,dv=O(e^L)$. The large-argument error is bounded by $C\int_{e^L}^{e^{2L}}|E(y)|\,dy/y=O(e^{2L}e^{-c\sqrt L})$. The $S$ remainders are $O(e^L+L^2)$ upon integrating $(L-u+O(1))e^u$ and $L+u+O(1)$.

For $c_f=\langle f,h\rangle$, $|c_f|\ll_R e^{-L/2}\|f\|_2$. The difference $q_X(f)-\langle B^0\Pi f,\Pi f\rangle$ equals $2\Re(\bar c_f q_X(f,h))-|c_f|^2q_X(h,h)$ with the first-argument-linear convention. Thus the normalized cross and diagonal bounds from (3), multiplied by $|c_f|$ and $|c_f|^2$, are each $O_R(e^{-c'\sqrt L})\|f\|^2$.

The other terms require a different estimate because $h$ moves and jumps at both endpoints. Integrating its two truncated exponentials gives $|\widehat h(t)|\ll(1+|t|)^{-1}$ uniformly for large $L$, hence $\|\Omega\widehat h\|_2=O(1)$. For the mixed cutoff error use (2) below $T_0/2$ and Cauchy–Schwarz above it. The bound is $C[A_L\ell_X+(A_L+\log T_0)/\sqrt{T_0}]\|f\|_2=O(\|f\|_2)$. For the diagonal use $|\widehat h|^2$ directly, giving $C[A_L\ell_X+(A_L+\log T_0)/T_0]=O(1)$. Multiplication by the respective $c_f$ factors finishes Theorem 18. Applying Lemma 14 for a *fixed smooth* test to the varying $h$ would not suffice. [Log 36](36_rank_one_pole_elimination_and_parity_analysis.md)

For zero-extended $f\in H^s_0(-R,R)$, the unprojected prime cutoff error is bounded by $A_L(\ell_X+C T_0^{-2s})\|f\|_{H^s}^2$ and the archimedean cap loss by $O(T_\infty^{-2s}\log T_\infty)\|f\|_{H^s}^2$. Together with the preceding $L^2$ projection estimate this proves

$$
|\langle B^0\Pi f,\Pi f\rangle-Q_R(f)|
 \ll_{R,s}(e^{-c'\sqrt{\log X}}+X^{1/2-2s})\|f\|_{H^s}^2 .
\tag{4}
$$

The infima on the fixed Sobolev unit sphere therefore converge. A bound for the full form on fixed tests along even one common exhaustion is equivalent to positivity on all such tests. A bound on the local negative part implies this sign, but the converse fails for general self-adjoint operators. A lower bound on one compressed quadratic form does not order the negative parts of two larger operators. [Log 37](37_negative_spectral_part_and_separation_analysis.md) · [Log 38](38_local_Hs_form_bounds_and_fixed_support_equivalence.md)

## 1. Prime jumps and a comparison on the pole complement

The digamma integral and Plancherel give the exact jump energy

$$
\mathcal E_L(g)=
\int_0^\infty\frac{e^{-v/2}}{1-e^{-2v}}\|g-T_vg\|_2^2\,dv+
\sum_{n<X}a_n\|g-T_{\log n}g\|_2^2 .
$$

Indeed the Fourier multiplier of each squared difference is $2(1-\cos tv)$. The first integral gives $\Omega(t)-\Omega(0)$ and the sum gives $A_L-P_L(t)$. For $g=D_0h$, both exponential moments vanish by integration by parts. Thus the first inequality that would finish this route is

$$
\boxed{\ \mathcal E_L(D_0h)\ \ge\ (A_L-\Omega(0))\|D_0h\|_2^2,
\qquad h\in\mathcal D,\quad \operatorname{supp}h\subset(-L,L).\ }
\tag{5}
$$

It is enough to take both real parities. This is an exact unmodified-form target. Indeed $D_0\mathcal D$ is the entire space of compact smooth tests whose two pole moments vanish. The inverse of $D_0$ on the line is convolution with $e^{-|u|/2}$, and the two possible exponential tails of this inverse vanish precisely under those moment conditions. The Laplace argument below proves sufficiency of positivity even on this subspace. Dropping the subtracted diagonal in (5) loses $A_L-\Omega(0)\asymp\sqrt X$. A tighter norm estimate for the prime operator alone still has to pay this diagonal on the particular test.

To retain the cancellation, define the prime discrepancy in logarithmic coordinates by

$$
D(v)=2(e^{v/2}-1)-\sum_{\log n\le v}a_n,\qquad
b(t)=\Omega(t)+(1/4+t^2)^{-1}.
$$

Writing $2\cosh(v/2)=e^{|v|/2}+e^{-|v|/2}$ and integrating the discrepancy by parts gives, for every compact smooth $g$ including $D_0h$,

$$
Q(g)=\int b(t)|G(t)|^2\,\frac{dt}{2\pi}
       -2\int_0^\infty D(v)\,\Re C_{gg}'(v)\,dv .
\tag{6}
$$

This tests an actual coupling. The smooth PNT main term leaves a negative low-frequency symbol, $b(0)=4-\gamma_{\rm E}-\pi/2-3\log2-\log\pi<-1.37$. The required comparison is $2\int D\,\Re C_{gg}'\le\int b|G|^2\,dt/(2\pi)$ for all $g=D_0h$. An absolute PNT error estimate throws away precisely the contribution that has to restore this sign. True-prime information enters, for example, in the exact convolution identity $\lambda * b_{\mathbb N}=v b_{\mathbb N}$ on the positive half-line, where $\lambda=\sum a_n\delta_{\log n}$ and $b_{\mathbb N}=\sum_{n\ge1}n^{-1/2}\delta_{\log n}$. It follows coefficient by coefficient from $\sum_{d\mid n}\Lambda(d)=\log n$. Its Laplace transform gives $\int e^{-sv}\,dD(v)=1/(s-1/2)+\zeta'(s+1/2)/\zeta(s+1/2)$ for $\Re s>1/2$. This gives the signed term in (6) exactly. Inverting the divisor sum introduces the signed Möbius coefficients, and yields no inequality for its pairing with $C_{gg}'$. The comparison in (6) remains unproved for the true comb.

### What the mock barrier actually proves

The class $\mathcal M_\theta$, $1/2<\theta<1$, permits signed measures on $x\ge1$ with $\psi_\nu(y)=\int_1^y\sqrt x\,d\nu(x)=y+O_\nu(y^\theta)$, variation and operator norm $O_\nu(\sqrt X)$ on the window, and mean squared symbol $O_\nu(\log^2 X)$ for $T\ge X$. The constants may depend on the measure. The first invalid inference in Logs 34 and 37 is applying a class-wide result to the true primes *before* establishing their membership. The classical error $O(y e^{-c\sqrt{\log y}})$ does not imply any of these fixed-power errors. This affects the printed proofs of Theorems 15, 18(4), 20(2) and the barrier cited in Log 38.

An unconditional counterexample is the positive measure $d\nu_0=dx/\sqrt x$ on $x\ge1$. Its $\psi_{\nu_0}=y-1$, total comb mass is $4(\sqrt X-1)$ including both shift signs, and its symbol is $2\Re[(X^{1/2+it}-1)/(1/2+it)]$. The operator norm is bounded by total mass, and the mean square is $O(X/T)=O(1)$. Equation (6) for this measure has $D=0$. A unit normalized dilation $h_R(u)=R^{-1/2}h(u/R)$ of any nonzero real even or odd test concentrates at $t=0$. The Rayleigh quotient for $D_0h_R$ tends to $b(0)<0$, by dominated convergence, so one can fix **one** such $R$ and a negative pole-orthogonal test in each parity. Its cutoff energy converges by (2). Its negative spectral contribution has lower limit at least the magnitude of that negative energy. This is a barrier even if a proposed template assumes positivity of the prime measure itself.

The **particular quartet in the logs** needs a separate check. In $v=\log x\ge0$ it adds $d\Delta=-2(\cosh(\sigma v)-1)\cos(\gamma v)\,dv$ to the true comb, with $0<\sigma<\theta-1/2$. It changes $\psi_\nu$ by $O(y^{1/2+\sigma})$, the variation by $O(X^\sigma)$, and the mean squared perturbation by $O_\gamma(X^{2\sigma}/T)$, by integrating its four exponential terms and the two unshifted oscillations. Thus its membership in $\mathcal M_\theta$ is equivalent to the true comb satisfying the class hypotheses. In particular the perturbation cannot manufacture the missing power error.

Here is a repair that retains this specific mock measure in the contradiction.

1. Given a finite $Y$, splice the true comb through $Y$ to $d\nu_0$ thereafter. This is $\nu_0$ plus a compact finite signed measure. It meets all the class hypotheses, including $\psi_\nu(y)=y+O_Y(1)$. Its exact form agrees with the true form on supports of diameter $<\log Y$. The finite difference acts by a bounded Fourier multiplier. Projection and cutoff corrections for that difference vanish on fixed tests, by $c_f\to0$, (2), and dominated convergence. For $\nu_0$, the unmodified pole-minus-prime kernel on the window is exactly $e^{-|u-v|/2}$, hence bounded. Its cutoff corrections satisfy the same bounds as above. Consequently a universal positivity conclusion would give true $Q\ge0$ on each fixed support, by choosing $Y$ afterwards.
2. Inside that reductio alone, positivity gives RH by the last section. The resulting $\psi(y)-y=O(\sqrt y\log^2y)$ puts the true comb in the required PNT class. Its variation is $O(\sqrt X)$, and its mean square follows from the Dirichlet-polynomial mean-value inequality $(T+O(X))\sum_{n<X}\Lambda(n)^2/n=O(T\log^2 X)$ for $T\ge X$. The original true-plus-quartet mock now belongs to $\mathcal M_\theta$.
3. For a fixed even real bump $\phi$ with $\widehat\phi(\gamma+i\sigma)\ne0$, reflect two translates about the origin, with a plus sign for even parity. Up to a fixed normalization their transform is $F_d(z)=\cos(dz)\widehat\phi(z)$. The exact quartet addition to the energy is $2\Re F_d(\gamma+i\sigma)^2-2F_d(\gamma)^2$. Choose arbitrarily large real $d$ so the leading term of $F_d(\gamma+i\sigma)$ is purely imaginary. The addition is then $\le-c e^{2\sigma d}$. With the difference of translates the transform is purely imaginary on the real axis. Dividing it by $i$ gives the same formula with a real-entire sine in place of the cosine and a translation phase shifted by $\pi/2$ from the cosine case. Under the RH just deduced, the true energy stays bounded in $d$ by the rapidly decaying real-axis envelope of $\widehat\phi$ and the zero count. Fix a single large $d$ in each parity.
4. Fixed-test convergence also holds for this mock **without** RH. Its physical perturbation is bounded by $Ce^{\sigma|u-v|}$, while $|h(v)|\ll e^{(|v|-L)/2}$. The mixed and diagonal pairings with $h$ are $O_f(e^{\sigma L})$ and $O(e^{2\sigma L})$, respectively. The factors $c_f=O_f(e^{-L/2})$ and $|c_f|^2$ make both vanish. For the filtered perturbation repeat the split (2) with symbol bound $O(X^\sigma)$ and $|\widehat h|\ll(1+|t|)^{-1}$. The mixed and diagonal high tails are $O_f(X^{\sigma-1/2})$ and $O(X^{\sigma-1})$. The negative value on the fixed test therefore survives on *every* exhaustion. This contradicts the universal full-form or negative-part conclusion.

This reasoning works even for templates also requiring any prescribed true-prime prefix. One can see this directly by splicing such a prefix to the tail density $e^{v/2}-2(\cosh(\sigma v)-1)\cos(\gamma v)>0$. The smooth background and the finite-prefix correction have bounded energy on the translated bumps, while the quartet contributes $\le-c e^{2\sigma d}$ along the phases just chosen. All constants may depend on the prescribed prefix.

## 2. A bulk counterexample to the boundary weight

For each parity the smallest nonnegative coefficient is

$$
\gamma_X^*=\max\left(0,\sup_{0\ne f\perp p}
\frac{-\langle H_Xf,f\rangle}{\int_{-L}^L e^{-2\beta(L-|u|)}|f(u)|^2\,du}\right).
\tag{7}
$$

At finite $X$ the weight is bounded below by $e^{-2\beta L}>0$. The proposal would require $\gamma_{X_j}^*=o(\sqrt{X_j})$ in both sectors. It would suffice for fixed tests since $\int w_X|\Pi f|^2\ll_R(e^{-2\beta(L-R)}+X^{-1/2}/(1+\beta))\|f\|^2$ on $[-R,R]$. The latter follows from $|h(u)|^2\ll e^{-(L-|u|)}$. This implication gives a reason to test (7).

### One finite check

The low-frequency profiles in the stored matrices suggested imposing a smaller physical support. At $X=64$ we used the common symbol on $[-r,r]$, $r=6/5$, with 28 orthonormal Legendre modes per parity. We imposed the pole constraint and $f(r)=f'(r)=0$. The following are **numerical** values for unit trial vectors. The energies were rescored by scalar Fourier integration and the weighted masses by physical integration independently of the candidate matrix.

| Parity | $\langle H_{64} f,f\rangle$ | $\int w_{64}\lvert f\rvert ^2$ | Quotient in (7) |
|---|---:|---:|---:|
| Even | $-6.80749\times10^{-14}$ | $6.56117\times10^{-20}$ | $1.04\times10^{6}$ |
| Odd | $-4.99141\times10^{-14}$ | $9.53391\times10^{-18}$ | $5.24\times10^{3}$ |

For reproduction, restrict the common Legendre assembly to orders $0,2,\ldots,54$ or $1,3,\ldots,55$ on $[-r,r]$, keeping the original $X=64$ filter and comb. In the simultaneous nullspace of the three constraints retain the eigenspace of $H_{64}$ below $10^{-9}$. Diagonalize its weight Gram matrix (110-point Gauss–Legendre on $[0,r]$ and reflection), discard weight eigenvalues below $2\times10^{-13}$ times its largest, and take the smallest generalized energy in the remaining space. Normalize in $L^2$ and correct the first three coefficients for the three constraints at 40 decimals. Rescore by $\int_0^{T_\infty}(\Omega_c-WP_L)|F|^2dt/\pi+\Omega(T_\infty)(\|f\|^2-\int_0^{T_\infty}|F|^2dt/\pi)$. The omitted prime tail contributes less than $3.3\times10^{-29}$ by (2)'s outer-tail analogue. Composite quadratures of orders 22 and 26 agreed to $5.5\times10^{-24}$ in energy. This single-window calculation motivated the following independent proof. [Matrix construction](../scripts/rank_one_parity_diagnostics.py) · [Stored profiles](../data/neg_spectral_part_and_separation.json)

### A family on every sufficiently large window

Fix a real even nonnegative smooth bump $b_*$ of integral one supported in $[-1/100,1/100]$, and let $J=\widehat b_*$. Write $\operatorname{sinc}(y)=\sin(y)/y$, $n=\lfloor4L\rfloor$, and choose $d=0$ for even and $d=1$ for odd. Define $f_n$ by

$$
F_n(t)=(it)^d(t^2+1/4)J(t)\operatorname{sinc}(t/5)^n .
\tag{8}
$$

In physical space this is a differential operator applied to $b_*$ convolved with $n$ uniform probability densities on $[-1/5,1/5]$. Thus $f_n\in\mathcal D$, $r_n=\sup|\operatorname{supp} f_n|\le n/5+1/100$, and $F_n(\pm i/2)=0$ gives $\Pi f_n=f_n$ exactly.

**Independent energy evaluation.** Put $g_m=(e^{imh_t u}\chi)*f_n$. Its support radius is at most $r_n+\delta/2<L$ for all sufficiently large $L$. Its two pole moments vanish. Applying (1) to each $g_m$ uses precisely the geometrically available primes, and gives the identity

$$
\langle H_X f_n,f_n\rangle=\sum_{|m|<M} Q(g_m)
+\int_{\mathbb R}\big[(1-W)\Omega-(\Omega-\Omega_c)\big]|F_n|^2\,\frac{dt}{2\pi}.
\tag{9}
$$

The first term is small in absolute value without any sign assumption. For $z=x+iy$, Parseval for Fourier series on the support interval of $\chi$ gives
$\sum_{m\in\mathbb Z}|\widehat\chi(z-mh_t)|^2=\delta\int|\chi(u)|^2 e^{2yu}\,du\le e^{|y|\delta}$. Cauchy–Schwarz therefore bounds the sum of the absolute filter products at $z,\bar z$ by $e^{\delta/2}$ throughout the zero strip. All nontrivial zeros satisfy $|\Re z_\rho|>14$ and $|\Im z_\rho|<1/2$, using only a verified finite initial zero count. Consequently $|\operatorname{sinc}(z_\rho/5)|\le q=5\cosh(0.1)/14<0.36$. Use finitely many additional sinc powers for polynomial decay in $|\Re z_\rho|$. The zero count $N(T)=O(T\log(2+T))$, with multiplicity, then gives

$$
\left|\sum_{|m|<M}Q(g_m)\right|\ll q^{2n-C}.
$$

Here and below $C$ in a fixed exponent is independent of $X$. The bound is $O(e^{-8.1L})$, whereas $X^{-3}=e^{-6L}$. No hypothesis on the location of the high zeros enters. [Platt's zero database](https://www.lmfdb.org/zeros/zeta/) · [Platt and Trudgian's finite-height verification](https://doi.org/10.1112/blms.12460)

To evaluate the second term of (9), put $k_X=(c_0\delta)^2/M$, where $\chi(u)=c_0 I_0(\beta\sqrt{1-(2u/\delta)^2})$ on its support. Normalization and $1\le I_0(v)\le e^v$ for $v\ge0$ give $e^{-2\beta}/M\le k_X\le1/M$. In particular $k_X\gg X^{-3}$. For any fixed small $\epsilon>0$, uniformly on $|t|\le\epsilon$,

$$
1-W(t)=\frac{2k_X}{\pi^2}\sin^2(\delta t/2)
+O\left(k_X\,\frac{1+\beta^2}{M}\right).
\tag{10}
$$

Indeed the summand for $|m|\ge M$ is $(c_0\delta)^2\sin^2\sqrt{x_m^2-\beta^2}/(x_m^2-\beta^2)$, $x_m=\pi m-\delta t/2$. Uniformly there $\sqrt{x_m^2-\beta^2}=|x_m|+O(\beta^2/|m|)$, and $\sin^2|x_m|=\sin^2(\delta t/2)$. Sum the resulting $O((c_0\delta)^2(1+\beta^2)|m|^{-3})$ error and use $\sum_{m\ge M}m^{-2}=1/M+O(M^{-2})$. This is the small leakage left at frequencies where $\Omega<0$.

Here are bounds on all discarded parts. For $\epsilon\le |t|\le T_0/2$, summing the same denominators gives $1-W\ll k_X$. The supremum of $|\operatorname{sinc}(t/5)|$ on $|t|\ge\epsilon$ is strictly below one. Reserving a fixed number of powers for integrability against $\log(2+|t|)$ makes this part $O(k_Xq_\epsilon^{2n-C})$ with $q_\epsilon<1$. For $|t|>T_0/2\asymp X$, use $1-W\le1$ and $|\operatorname{sinc}(t/5)|\le 5/|t|$. Both this integral and the archimedean cap loss are $O(e^{-cL^2})$. In the central region scale $t=y/\sqrt n$. Then $\operatorname{sinc}(t/5)^{2n}\to e^{-y^2/75}$ and a Gaussian majorant on $|t|\le\epsilon$ justifies the moments. In particular $\|f_n\|^2\asymp n^{-d-1/2}$ and the ratio of the $t^2$ moment to the mass is $75(d+1/2)/n\,(1+o(1))$. Since $n(1+\beta^2)/M\to0$, (9)–(10) give

$$
\boxed{\quad
\frac{\langle B^0 f_n,f_n\rangle}{\|f_n\|^2}
=\Omega(0)\frac{75\delta^2(d+1/2)}{2\pi^2}\frac{k_X}{n}\,(1+o(1))<0 .
\quad}
\tag{11}
$$

**Independent mass evaluation.** The support alone gives $\int w_X|f_n|^2/\|f_n\|^2\le \exp[-2\beta(L-r_n)]$. Combining this with (11) in (7) gives, separately for each parity,

$$
\gamma_X^*\ \ge\ c_d\,\frac{X^{-3}}n\,e^{2\beta(L-n/5-1/100)},\qquad
\liminf_{X\to\infty}\frac{\log\gamma_X^*}{(\log X)^2}\ge\frac15 .
\tag{12}
$$

This rules out every polynomial coefficient on the specified schedule. It also explains why the boundary-weighted estimate and a uniform $-o(1)I$ estimate cannot be ordered merely by comparing their tolerances. The magnitude in (11) tends to zero. For the negative-part route the relevant quantity is the **sum** $\sum_{\lambda_k<0}|\lambda_k|\,|\langle\Pi f,\phi_k\rangle|^2$ for a fixed $f$. A moving trial vector with small Rayleigh quotient does not estimate that sum. The mock fixed-test contradiction above survives even if normalized negative eigenfunctions become concentrated near the endpoints.

As a check on which form has been falsified, the **original** $Q(f_n)$ is positive for all sufficiently large $n$. All zeros of height at most $100$ have been verified on the line. One term from $\gamma_1\in(14.13,14.14)$ gives at least $c|\operatorname{sinc}(\gamma_1/5)|^{2n}$, with $|\operatorname{sinc}(\gamma_1/5)|>0.10$ and $J(\gamma_1)>0$ by the choice of bump. All other terms in that finite range are nonnegative. The absolute sum above height $100$ is $O((5\cosh(0.1)/100)^{2n-C})$ by the same tail estimate. This finite-height arithmetic input proves the sign on the specific family (8), in both parities. It does not give (5) for arbitrary $h$. [Low-zero data](https://www.lmfdb.org/zeros/zeta/) · [Rigorous finite verification](https://arxiv.org/abs/2004.09765)

## 3. A Gram representation and the missing continuation

There is an arithmetic Gram map on **arbitrary supports** for an explicitly damped kernel. It gives a direct test of the idea that one could recover the required moments by removing the damping. For $a>1/2$, put $s=1/2+a+it$, $\xi(s)=s(s-1)\pi^{-s/2}\Gamma(s/2)\zeta(s)/2$, and $D_a(t)=2\Re(\xi'/\xi)(s)$. The centered Hadamard product, paired under $\rho\mapsto1-\rho$, gives

$$
D_a(t)=2\sum_{\rho}m_\rho
 \frac{1/2+a-\Re\rho}{(1/2+a-\Re\rho)^2+(t-\Im\rho)^2}>0,
$$

where this sum is over distinct zeros. The real-part sum converges absolutely. The even centered product has no independent linear exponential factor. Thus $J_a f(t)=\sqrt{D_a(t)}\,F(t)$ maps $\mathcal D$ into $L^2(\mathbb R,dt/(2\pi))$. Define $Q_a$ by the following geometric formula, which extends to $0\le a\le1/2$ on compact supports.

$$
\begin{aligned}
Q_a(f,g)={}&\int_{\mathbb R}2e^{-a|v|}\cosh(v/2)\, C_{fg}(v)\,dv\\
&+\int_{\mathbb R}\big(\Re\psi(1/4+a/2+it/2)-\log\pi\big)
              F(t)\overline{G(t)}\,\frac{dt}{2\pi}\\
&-\sum_{n\ge2}\Lambda(n)n^{-1/2-a}\,[C_{fg}(\log n)+C_{fg}(-\log n)] .
\tag{13}
\end{aligned}
$$

For $a>1/2$, expanding $\xi'/\xi$ gives exactly $Q_a(f,g)=\langle J_af,J_ag\rangle$. The pole term comes from $2\Re(1/s+1/(s-1))$, the gamma derivative supplies the middle line, and the absolutely convergent Euler product gives the last line. All three terms are necessary. For each finite family of tests, (13) converges entrywise to its exact Weil Gram matrix as $a\downarrow0$, by compact support and rapid Fourier decay. **The first missing inequality** is positivity of these matrices on a sequence $a\downarrow0$ (equivalently it suffices to prove $\liminf Q_a(f,f)\ge0$ for every fixed $f$). The construction of $J_a$ only provides it for $a>1/2$.

The obstacle can be seen at the level of two moments. Undoing an exponential damping on lags multiplies the off-diagonal of a two-point translation Gram matrix by $e^{a|v|}$. Applied to the positive all-ones matrix the determinant becomes $1-e^{2a|v|}<0$ for $v\ne0$. This rules out a positivity-preserving inversion based on damping alone. For this particular $\xi$, an alternative sufficient lemma would be $\Re(\xi'/\xi)(s)\ge0$ at every regular point of $\Re s>1/2$. Immediately to the left of any zero in this open half-plane its pole violates that inequality. The Euler-product argument above does not continue the inequality across this potential obstruction.

For the local-extension proposal the precise requirement is a sequence of positive measures reproducing $\int F_i\overline{F_j}\,d\mu$ up to errors tending to zero for **every** prescribed finite family $(f_i)$, with the target entries $Q(f_i,f_j)$ of (1). Then testing arbitrary coefficient vectors proves positivity of every target matrix. The finite Toeplitz decompositions reproduce their specified translated-spline moments after positivity of the input matrix has been established. Agreement of selected atoms across meshes or good predictions of held-out moments do not prove the all-family requirement. Formula (13) provides a family with specified moments at every $a$ and makes explicit where their verified positivity stops. [Suzuki on local positive extensions](https://arxiv.org/abs/2611.33001)

## Audit ledger for the remaining results

The verdicts below refer to the stated scope of each result. “Computationally certified” means a finite input with a continuum enclosure or an exact finite-algebra certificate. Constants quoted here have slack because several JSON fields are rounded summaries. The archival certificate generators and their saved budgets were inspected without repeating the large Cholesky runs. The targeted calculations concerned the enlarged-window Schur bound, the claimed Fourier node, and the boundary witness.

| Logs and results | Verdict |
|---|---|
| 29–30, Theorems 1, 4, 7 and the $1.6$ control | **Computationally certified.** For total support lengths $1.6,\log8,\log9,\log11$, the original $Q$ has respective lower constants $1.01\times10^{-17},3.54\times10^{-33},1.97\times10^{-38},6.29\times10^{-49}$ times $\lVert f\rVert ^2$, in both parities. Translation and inclusion cover shorter supports. The $X=11$ ledger uses 810 modes per parity, 7,380 quadrature nodes, 260-bit integers and both pole signs. [Window ledger](../data/certified_window_positivity.json) · [Log 9 ledger](../data/certified_mollified_log9.json) · [Log 11 ledger](../data/certified_mollified_log11.json) |
| 29, Theorem 2 | **Computationally certified.** The exact two spline pencils at $q=15,20$ have simple lowest eigenvalues. A Rayleigh upper bound and a shifted positivity test on a codimension-one subspace give gaps with ratios exceeding $16.49,18.30$. This justifies the corresponding finite shift construction. [Spline certificate](../data/certified_spline_simplicity.json) |
| 29, Proposition 4.1 and Theorems 3, 5 | **Proved with scope corrections.** The high-pass compression uses the actual translation norm on the enlarged window. Its unweighted Schur bound need not be $\le A_L/2$. At $X=11,\delta=.45$ the row attaining the enlarged Schur bound gives $3.66142779>A_L/2=3.53750281$. Enumerate the thresholds $i,j$ in $\{1\}\cup\{n<X:\Lambda(n)>0\}$ with $ij<Xe^\delta$ and maximize $s(i)+s(j)$, $s(i)=\sum_{n\le i}a_n$. The maximizing pair is $(2,8)$. At $X=9,\delta=.4$ it is $(1,8)$. This directly repairs the skipped near-coincident intervals in the implementation for these runs. The $X=11$ run used the correct value. Simultaneous prime-phase recurrence gives the Kronecker obstruction to a frequency-independent improvement of the high-pass norm. |
| 29, asymptotic norm and physical-space split | **Proved** on the original window, $\lVert P_L\rVert \sim e^L$. One can justify the density approximation with a weighted Schur test. For the positive translation kernel use the Schur weight $p_e$. The partial sums $\sum_{\log n\le v}a_n=2e^{v/2}+o(e^{v/2})$ by PNT. Stieltjes integration by parts against $p_e(u\pm v)$, $0\le v\le L\mp u$, with $\lvert p'_e\rvert \le p_e/2$, gives a uniform relative $o(e^L)p_e(u)$ error. Split at a fixed large $v$, and bound the resulting integral and endpoint terms by $O(e^Lp_e(u))$. For the main density the kernel is $e^{\lvert u-v\rvert /2}=2\cosh((u-v)/2)-e^{-\lvert u-v\rvert /2}$. The decaying exponential acting on $p_e$ is $O(Lp_e)$ since $p_e(v)/p_e(u)\le e^{\lvert u-v\rvert /2}$. Thus $P_Lp_e/p_e=e^L(1+o(1))$ uniformly, giving upper and lower bounds by Schur and Rayleigh. **Numerical** for reported boundary-jump rates, eigenvector profiles and finite modulated norm fractions. |
| 30–32, Theorems 8–11 | **Proved** for the regularized compression inequality, exact Kaiser partition and lattice stopband estimate. Nonvanishing of a filter at a resonance alone does not prove attainment of the full unregularized norm. **Computationally certified** band inequalities with additive losses below $9.22\times10^{-11}$ at $X=16$, $\pm[150,300]$, and $9.95\times10^{-10}$ at $X=32$, $\pm[280,380]$. The covered band symbols and per-band prime constants are finite-window conclusions. Global crossover extrapolations, onset estimates and localization scans are **numerical**. [Band 16](../data/certified_gabor_band_X16.json) · [Band 32](../data/certified_gabor_band_X32.json) |
| 33, Theorem 12 and Theorems 13a–b | **Proved** for the three-way partition, outer compression, Legendre tail budget for the prescribed number of bands, taper-shell bound and compact frequency sign obstruction. Use $M_{L,\delta}\le A_L$ and choose the outer cutoff from the actual enlarged-window norm. The universal half-mass assertion fails as above. The polynomial in the compact-band proof acts as $p(-i\partial_u)$. **Conditional** for assembly from a summable bound on the intermediate losses. **Unsupported** for a general super-exponential bound on interior negative loss. The edge scans, proposed scalings, and constituent/coupled split failures in the displayed matrices are **numerical**. |
| 34–35, low remainder and Theorem 16 | **Computationally certified** lower bounds $q_X\ge-\eta_X I$ with $\eta_X<1.65\times10^{-14},6.19\times10^{-16},2.03\times10^{-17}$ at $X=8,16,32$. They include the parity poles and concern the capped credit-free form. They also restrict to its pole complement at the recorded parameters. Those runs used integer $\beta=18,20,22$ and $T_\infty=240,270,320$ respectively. The parameter schedule of Logs 36–38 differs. The earlier high-precision sign tests, the $T_0$ sensitivity and the $X=64$ results are **numerical**. [Cap 8](../data/certified_Qlo_arch_cap_X8.json) · [Cap 16](../data/certified_Qlo_arch_cap_X16.json) · [Cap 32](../data/certified_Qlo_arch_cap_X32.json) |
| 35–36, Theorems 17 and 19 | **Proved.** The two rank-one sign tests, pseudoinverse kernel conditions, parity Schur complement and Galerkin residual identity follow from block algebra. The capped operator is a compact perturbation of the positive scalar $\Omega(T_\infty)I$, so an eigenvalue at a nonpositive threshold is isolated when present. The digamma jump identity holds on its form domain. $\Omega(0)=-5.372183419\ldots$. The numerical Morse indices, approximate cancellation at the threshold, eigenvector lifts, secular ratios and Krylov margins supply **numerical** evidence only. |
| 36–38, near-zero modes, plateau and local bounds | **Numerical** for frequency separation, endpoint localization, negative-part sums and the 36-mode local $H^1$ comparisons. The mock matrices add the unfiltered finite-rank quartet to the filtered background. The literal filtered mock has the same fixed-test limit but need not have the same finite eigenpairs. The “node” tests have a small residual Fourier value. At $R=.8$ the relevant unnormalized integral is about $-6.4262\times10^{-4}$. **Unsupported** for the exact $2b(f)^2$ plateau. In fact one supporting asymptotic fails. For $v_b=\sin(\gamma u)\sinh(\sigma u)$ or $\cos(\gamma u)\sinh(\sigma u)$, direct integration gives $2\lVert v_b\rVert ^2/X^\sigma=1/(4\sigma)\mp\Re[e^{2i\gamma L}/(4(\sigma+i\gamma))]+O((1+L)X^{-\sigma})$. The persistent oscillation already contradicts the claimed equivalent $1/(2\sigma)$. None of the barrier proofs needs the plateau. [Mock construction](../scripts/neg_spectral_part_and_separation.py) · [Local comparison](../scripts/local_Hs_form_bounds.py) |

**Code checks.** The positive-window reductions combine interval bounds for the symbol and quadrature, enclosed Bessel and pole vectors, exact integer residuals for the finite block, and analytic tail and cross-block bounds. The $\log 11$ even-sector operator enclosure error is below $2.48\times10^{-61}$ and the integer residual below $2.86\times10^{-76}$, compared with a lower shift of order $10^{-49}$. In the Gabor implementation the Bessel worker serializes a radius by rounding to 25 significant digits. Inflate that radius by $1+10^{-23}$ on reading, or its quadratic error contribution by $1+10^{-22}$ in checking the budget. This repairs the direction of rounding within the slack in the band constants quoted here. The JSON summaries record the budgets and extremal residuals. The generators are needed to reconstruct the integer witnesses. [Building blocks](../scripts/rigorous_building_blocks.py) · [Integer residuals](../scripts/exact_int_linalg.py) · [Mollified window certifier](../scripts/certified_mollified_log9.py) · [Gabor certifier](../scripts/certify_gabor_band_X16.py) · [Capped-form certifier](../scripts/certify_Qlo_arch_cap.py) · [Zhu's finite reduction](https://arxiv.org/abs/2608.24827)

### Earlier branches referenced in the logs

The earlier archive uses different window conventions in places. Its following results are independent of the implication (5). The labels specify which consequences can enter a global proof. The archive index is `research/README.md` in the separate `hilbert` checkout.

| Logs | Results and verdicts |
|---|---|
| 00–05 | **Proved** under the respective polynomial and dispersion hypotheses for finite Rodríguez–Villegas reflection and line theorems, the beta/Fourier representation, the Gamma edge limit, its scaled zero lattice, and the bounded-dispersion limit kernels. The Hurwitz/Rouché conclusions require the stated local convergence and nonzero limiting function. Explicit polynomial coefficients are exact algebra. The larger zero surveys are **numerical**. Identifying those limits with $\xi$ is **unsupported**. The proposed diffuse $T^{2/3}$ zero-count law is **unsupported** by the stated steepest-descent argument without uniform errors and a zero count. |
| 06–07 | **Proved** in the stated models for Ehrhart reciprocity, the finite-rank prime-frequency obstruction, the weighted Ihara determinant, the finite graph counting mismatch and the unwanted mixed cycles under the proposed gluing. Polytope root distributions from computation are **numerical**. |
| 08–10 | **Proved** for inverse Rodríguez–Villegas identities, the Stieltjes theta–logistic profile, the finite-degree inverse-instability counterexample, theta–Bernstein approximation on compact subregions, finite fermionic supertraces, the prime/Mellin response and multiplicative-convolution formulas in their convergence domains. Large inverse-polynomial root plots and conditioning estimates are **numerical**. A general line theorem for the approximants is **unsupported**. |
| 11–14 | **Proved** for individual Hermite–Biehler components, the explicit positive-mixture counterexample, the auxiliary prime Fock and Fredholm models, the convolution ground-state obstruction, finite-rank transform obstruction, the single-component reflectionless model, the finite-order deformation, and archimedean scaling identities. The proved monotone-likelihood-ratio property of the theta amplitudes supplies no common interlacing theorem. The potential reconstructed from a prescribed theta ground state recovers that state by design. **Numerical** for collision trends and finite zero comparisons. Passage from component reality to reality of the full theta mixture is **unsupported**. The Li/Weil implication under full positivity is **conditional**. |
| 15–19 | **Proved** within the displayed local models for the half-density prime factor, eta holonomy, mixed-return obstruction, prime-circle absorption formula, semilocal Li identities and their prime remainders. The proposed general genus and cusp-order rules have counterexamples in the archive. Low-lying spectral matches, regulator comparisons and finite trace validations are **numerical** where they use computed data. The relative theta-lift pairing does not furnish the positive untwisted Weil space. A claimed external GRH proof plays no role here. |
| 20–24 | **Proved** for the stated Sonin transport and cutoff trace identities. The prolate, first-prime, symmetric 2-adic and adelic witness scans and residual sizes are **numerical**. Symbol-sign arguments exclude the specified pointwise positive-multiplier realizations. A general obstruction to nonlocal Gram maps is **unsupported**. |
| 25–28 | **Conditional** finite moment extensions from positive input, and **proved** algebraic shift, node and Markov-minorant identities under their stated rank hypotheses. Stable nodes, held-out moments, LP-derived masses on rounded moments, and growing-window agreement are **numerical** or conditional on exact moment enclosures. Log 28's continuum certification was **unsupported as written** because its ellipse quadrature factor lacked $\rho^2$, and nodes, special functions and roundoff needed enclosures. Log 29 supplies the replacements in the certified cases above. |

## Conditional identification of the global operator

Assume (5) for all $h$, or the common fixed-test liminf in the question. Equation (4) in the latter case gives $Q\ge0$ on $\mathcal D$. In the former the jump identity directly gives positivity on the translation-invariant subspace $D_0\mathcal D$.

**Reality of the spectral parameters.** For $f\in D_0\mathcal D$, positivity there and translation invariance give $|Q(T_v f,f)|\le Q(f,f)$. Its one-sided Laplace transform is holomorphic for $\Re z>0$. For $\Re z>1/2$, formula (1) and absolute convergence identify it as

$$
\sum_{\rho\ {\rm distinct}}
 \frac{m_\rho F(z_\rho)\overline{F(\bar z_\rho)}}{z+i z_\rho}.
\tag{14}
$$

Smooth compact support gives arbitrary polynomial decay of $F$ uniformly on the zero strip, so (14) extends meromorphically with locally normal convergence away from the displayed poles. If $\Im z_\rho>0$, then $-iz_\rho$ lies in the holomorphy half-plane. Choose $f=D_0h$, with $h$ a unit-integral bump supported sufficiently near zero that $\widehat h$ at $z_\rho$ and $\bar z_\rho$ is close to one. The factor $z_\rho^2+1/4$ never vanishes at a nontrivial zero. Thus (14) has a nonzero residue, a contradiction. Symmetry under $\rho\mapsto1-\bar\rho$ excludes $\Im z_\rho<0$ as well. This proves RH **from** the assumed inequality and validates the restricted-test criterion (5). With every $z_\rho$ real, (1) now gives full positivity for all $f\in\mathcal D$.

**Hilbert space and translations.** Let $\mu=\sum_{\gamma\ {\rm distinct}}m_\gamma\delta_\gamma$ for the signed real ordinates. Let $\mathcal N=\{f\in\mathcal D:Q(f,f)=0\}$. Then $\mathcal N$ is exactly the kernel of $f\mapsto(F(\gamma))_\gamma$. Completing $\mathcal D/\mathcal N$ in $Q$ gives an isometry into $L^2(\mu)$. Its image is dense. Fix any atom $\gamma$ and any unit-integral $b_1\in\mathcal D$. The tests $N^{-1}e^{i\gamma u}b_1(u/N)$ have transforms $\widehat b_1(N(t-\gamma))$. As $N\to\infty$ these tend to $\mathbf1_{\{\gamma\}}$ in $L^2((1+t^2)\mu)$ by rapid decay, the polynomial zero count and dominated convergence. Finitely supported sequences are dense there and in $L^2(\mu)$. This proves both surjectivity after completion and density in the graph norm below.

Translation descends as $U_v[f]=[T_v f]$ and acts as multiplication by $e^{-iv\gamma}$. It is unitary and strongly continuous by dominated convergence. In multiplicative coordinates $x=e^u$ with Haar measure $dx/x$ this action sends the argument $x$ to $e^{-v}x$. Stone's generator in the convention $U_v=e^{-ivH}$ has $H[f]=[-i\partial_u f]$ on the test core and, in spectral coordinates,

$$
(Ha)(\gamma)=\gamma a(\gamma),\qquad
\operatorname{Dom}(H)=\left\{a\in L^2(\mu):
  \sum_\gamma m_\gamma\gamma^2 |a(\gamma)|^2<\infty\right\}.
$$

The spectrum is precisely the set of distinct signed ordinates, since there is no finite accumulation point. Each eigenspace is one-dimensional. The weight $m_\gamma$ multiplies $F(\gamma)\overline{G(\gamma)}$ in the Weil inner product. The spectral measure of a vector $a$ has mass $m_\gamma|a(\gamma)|^2$ at $\gamma$. The ordinary Hilbert-space trace, when defined, counts the distinct eigenvalues once each. The unconditional step still missing for this operator is (5), or equivalently positivity of (1) on arbitrary fixed supports. Equation (12) removes the specified boundary-weighted estimate as a way to obtain it.
