# The modular cusp and positivity of fixed-point derivatives

**Verdict.** Global positivity and the self-adjoint dilation generator remain open. The full Jacobi identity gives an unconditional mixed estimate for the exact kernel in each parity. In logarithmic distance \(r\) from the edge of the theta strip, the normalized form on **all** coefficient profiles in \(L^2(R,\infty)\) differs from an explicit positive Laplace Gram operator by \(O(e^{-R})\) in Hilbert–Schmidt norm. This gives an infinite-dimensional positive subspace, an \(O(e^{-R})\) bound on its coupling to its complement, and positive spans of finite derivative polynomials at the origin. The strict relative lower comparison that would extend this proof to arbitrary coefficients is false in each parity.

## The fixed-point implication

Use the positive ambient space \(\mathcal H=\ell^2(\{z_\rho\},m_\rho)\), the bounded pairing \([x,y]=\sum m_\rho x(z_\rho)\overline{y(\bar z_\rho)}\), and \(b_u(z)=\int_0^\infty k(s+u)e^{izs}\,ds\). Put \(a=\pi/4\). The vector \(b_u\) is holomorphic for \(|\Im u|<a\). One integration by parts gives a locally uniform \(O((1+|z|)^{-1})\) bound at the nodes, which suffices by the zero count. The real mixed identity extends to \([b_u,b_v]=L(u,\bar v)\) by holomorphy. The closed span of the derivatives \(b_0^{(m)}\) contains the real curve by the identity theorem applied to each continuous annihilator. That curve is total by the resolvent argument of Log 45. Hence positivity of every \(J^{(N)}\) at zero would give positivity on \(\mathcal H\). Reflection \(L(-u,-v)=L(u,v)\) makes the odd and even derivative blocks orthogonal for this pairing. [Log 45, mixed identity and density](45_coupled_theta_form.md) · [Log 39, Weil form and detection](39_global_operator_audit.md)

For clarity, the exact energy of a finite polynomial \(P\) is
\[
 [P(\partial)b_0,P(\partial)b_0]
 =2\int_0^\infty \left(s|F(s)|^2+
       \Re\{P'(\partial)k(s)\overline{F(s)}\}\right)ds,\qquad
 F=P(\partial)k.
\]
Both terms come from differentiating the integrated kernel. The estimates below keep their sum through holomorphic evaluation.

## Two arithmetic estimates at the edge of the strip

Define \(D(t)=L(it,-it)=2\int_0^\infty s|k(s+it)|^2ds\), \(d(t)=\sqrt{D(t)}\), and \(\kappa=9/2\). As \(\delta=a-t\downarrow0\), put \(q=\pi\sin(2\delta)\). Then
\[
 \sup_{|t|<a}|k(it)|<\infty,\qquad
 D(t)=2\pi^4\Gamma(9/2)(2q)^{-9/2}
 \left(\log^2(1/q)+O(\log(1/q))\right).                 \tag{1}
\]
The first estimate controls a boundary term *after* integration. The second determines the mixed kernel's scale.

For the first, write \(\vartheta_3(\tau)=\sum_{n\in\mathbb Z}e^{\pi i n^2\tau}\). With \(\tau=i e^{2z}\) the exact normalization is \(k(z)=\tfrac12(\partial_z^2-\tfrac14)(e^{z/2}\vartheta_3(\tau))\). Along \(z=it,\ t\uparrow a\), write \(\tau=-1+w\). The unit translation and inversion identities give
\[
 \vartheta_3(-1+w)=(-iw)^{-1/2}
          \sum_{n\in\mathbb Z}\exp\!\left(-\pi i(n+1/2)^2/w\right).
\]
Here \(|w|\asymp\delta\) and \(\Im(-1/w)\asymp1/\delta\). The half-integer lattice has no zero mode. The right side and its first two \(z\)-derivatives are \(O(\delta^{-C}e^{-c/\delta})\), by differentiation of the convergent series. Evenness gives the other endpoint. This uses the transformation at the odd cusp in addition to inversion on the positive imaginary axis. [Jacobi transformations, NIST DLMF §20.7(viii)](https://dlmf.nist.gov/20.7.viii)

Here are the details of the integrated estimate. Set \(y=e^{2s}\), \(p=\pi\cos(2\delta)\), and \(S_j(y)=\sum_{n\ge1} n^j e^{-(q+ip)n^2y}\), for \(j=2,4\). In the exact theta series, the two terms in \(k(s+it)\), apart from the common \(e^{(s+it)/2}\), are \(4\pi^2 e^{4it}y^2S_4(y)\) and \(-6\pi e^{2it}yS_2(y)\). Define
\[
 I_j=\int_1^\infty y^{j-1/2}\log y\,|S_j(y)|^2dy.
\]
The leading square in \(D\) equals \(8\pi^4 I_4\), the lower square is \(18\pi^2 I_2\), and their cross term is bounded in modulus by twice the geometric mean. For each \(q>0\) all interchanges are absolutely convergent.

Put \(\nu=j+1/2\). Substituting \(v=2qn^2 y\) on the diagonal gives exactly
\[
 I_{j,\mathrm{diag}}=(2q)^{-\nu}
 \int_{2q}^\infty v^{\nu-1} e^{-v}
 \sum_{n\le B}\frac{2\log(B/n)}n\,dv,\qquad B=\sqrt{v/(2q)} .
\]
The inner sum is \((\log B)^2+O(1+\log B)\) by integral comparison with the decreasing summand. Integrating the first two logarithmic moments of the gamma density gives \((2q)^{-\nu}(\tfrac14\Gamma(\nu)\log^2(1/q)+O(\log(1/q)))\).

To bound the off-diagonal, integrate twice against \(e^{-ip(n^2-m^2)y}\), where \(p\) is bounded away from zero. For \(h=q(n^2+m^2)\), \(\beta=j-1/2>1\), and \(g_h(y)=y^\beta\log y\,e^{-hy}\), one has \(g_h(1)=0\) and
\[
 |g'_h(1)|+\int_1^\infty |g''_h(y)|dy
 \ll_\beta e^{-h/2}\{1+h^{1-\beta}(1+\log^+(1/h))\}.
\]
This follows by differentiation and scaling \(hy\) for \(h\le1\), and exponential decay for \(h\ge1\). On \(N\le n<2N,\ m<n\), the sum of \((nm)^j/(n^2-m^2)^2\) is \(O_j(N^{2j-1})\), using \(n^2-m^2\ge n(n-m)\). The dyadic sum gives \(I_{j,\mathrm{off}}=O(q^{-(j-1/2)}(1+\log(1/q)))\). Indeed below \(N=q^{-1/2}\) the power of \(N\) after the variation bound is \(2j-1+2(1-\beta)=2\). Above that cutoff the sum decays exponentially in \(qN^2\). This saves a full power of \(q\) against the diagonal scale. The lower square and its cross term are absorbed in the error in (1).

**Recovering the two lower logarithmic coefficients.** There is a quadratic polynomial \(P_2\) with positive leading coefficient such that
\[
 D(a-\delta)=\delta^{-\kappa}P_2(\log(1/\delta))
 +O\!\left(\delta^{1-\kappa}(1+\log^2(1/\delta))\right).           \tag{1a}
\]
For a formula put \(H(x)=\sum_{n\ge1}n^8e^{-2xn^2}\). Four differentiations of Gaussian Poisson summation give \(H(x)=h_0x^{-\kappa}+O(x^{-C}e^{-c/x})\) at zero, where \(h_0=\Gamma(\kappa)/(2\cdot2^\kappa)\). Put \(B(x)=x^{\kappa-1}H(x)-h_0\mathbf1_{x<1}/x\), \(b_j=\int_0^\infty B(x)(\log x)^jdx\), \(j=0,1\). Both integrals converge absolutely. In the diagonal integral substitute \(x=qy\). With \(\ell=\log(1/q)\) the result is
\[
 I_{4,\mathrm{diag}}=q^{-\kappa}\big(h_0\ell^2/2+b_0\ell+b_1\big)+O(e^{-c'/q}).
\]
Here the \(h_0\) term is integrated exactly on \([q,1]\); extending the \(B\) integral to zero costs the displayed error for some \(c'>0\). The off-diagonal bound above and Cauchy–Schwarz on the \(S_2,S_4\) cross term cost \(O(q^{1-\kappa}(1+\ell^2))\). Since \(q=2\pi\delta(1+O(\delta^2))\), the polynomial in (1a) is \(8\pi^4(2\pi)^{-\kappa}(h_0 l^2/2+b_0l+b_1)\) at \(l=\log(1/\delta)-\log(2\pi)\). This second use of the modular identity is what improves the mixed error below from inverse logarithmic to a power of the distance to the strip edge.

## The mixed estimate for arbitrary coefficients

For \(|t|,|v|<a\), let \(m=(t+v)/2,\ c=(t-v)/2\). Translating the contour for the already integrated kernel gives the exact identity
\[
 L(it,-iv)=D(m)+2\int_0^c y\,k(i(y+m))k(i(y-m))\,dy .             \tag{2}
\]
Indeed the substitution \(w=s+ic\) gives \(2w k(w+im)k(w-im)\); shifting the ray to the real axis leaves the displayed segment. The horizontal end at infinity vanishes by the theta tails on each closed substrip. The segment lies in the open strip and (1) bounds its contribution uniformly by \(C|t-v|^2\). In particular \(L(it,iv)=O(1)\) for \(0\le t,v<a\), since its midpoint in (2) lies in \([-a/2,a/2]\). For comparison, the even model \(k(s)=e^{-s^2}\) also satisfies (2), but has \(L(u,v)=e^{-u^2-v^2}/2\) and bounded \(D(t)\) at \(a\). The arithmetic growth and cusp cancellation in (1) supply the estimates used next.

Parametrize \(t=t_r=a-e^{-r}\). In the two derivative parities put
\[
 e_r^\pm=\frac{b_{it_r}\pm b_{-it_r}}{\sqrt2\,d(t_r)},\qquad
 G^\pm(r,s)=[e_r^\pm,e_s^\pm],\qquad
 W(r,s)=\operatorname{sech}^{\kappa}((r-s)/2).
\]
The cross-parity pairing is zero. There is an absolute \(C\) such that for sufficiently large \(r,s\), with \(d=|r-s|\),
\[
 |G^\pm(r,s)-W(r,s)|
 \le \frac{C(1+d)}{\min(r,s)}W(r,s)
       +C\frac{e^{-\kappa(r+s)/2}}{rs}.                            \tag{3}
\]
In fact \(G^\pm=(L(it_r,-it_s)\pm L(it_r,it_s))/(d(t_r)d(t_s))\). Equation (1) reads \(D(a-\delta)=C_0\delta^{-\kappa}\log^2(1/\delta)(1+O(1/\log(1/\delta)))\) with \(C_0>0\). At the midpoint in (2) the distance is \((e^{-r}+e^{-s})/2\). The normalized power factor is exactly \(W\). The midpoint logarithm is between \(\min(r,s)\) and \(\min(r,s)+\log 2\); its square divided by \(rs\) differs from 1 by \(O((1+d)/\min(r,s))\). The two bounded contour contributions give the last term of (3).

Write \(G_R^\pm,W_R\) for the integral operators of these kernels on \(L^2(R,\infty;dr)\). Integrating (3) in either variable and applying the Schur test gives
\[
 \|G_R^\pm-W_R\|_{2\to2}\le C/R,\qquad G_R^\pm\succeq-(C/R)I.    \tag{4}
\]
For compact coefficient profiles these are precisely the double integrals of the original mixed form. Boundedness extends the forms to all \(L^2\) profiles. No ambient convergence of an unbounded-interval vector integral is needed. The sign of \(W_R\) follows from its positive Fourier multiplier on the full line,
\[
 w(\xi)=\frac{2^\kappa}{\Gamma(\kappa)}
              |\Gamma(\kappa/2+i\xi)|^2,
\]
by the substitution \(x=e^u\) in the Fourier transform and the beta integral. [Euler's beta integral](https://dlmf.nist.gov/5.12.E3)

**A positive Gram with a power-saving error.** Solve the triangular system for the real quadratic \(V\) specified by
\[
 \int_0^\infty x^{\kappa-1}e^{-2x}V(l+\log x)\,dx=P_2(l).
\]
The diagonal of this linear system is \(\Gamma(\kappa)/2^\kappa>0\), so \(V\) has positive leading coefficient. Define \(\omega(x)=x^{\kappa-1}\max(1,V(\log x))\). Clipping changes the Laplace integral by \(O(1)\) because the change has compact support in \(x>0\). Set \(\delta_r=e^{-r}\) and use the same positive kernel in each parity,
\[
 M(r,s)=\frac{\int_0^\infty e^{-(\delta_r+\delta_s)x}\omega(x)\,dx}
                    {d(t_r)d(t_s)} .
\]
At the midpoint scale \(\delta=(\delta_r+\delta_s)/2\), the numerator matches \(\delta^{-\kappa}P_2(\log(1/\delta))\) up to \(O(1)\), by rescaling the Laplace integral. In (2) use (1a) at that scale. The normalized error satisfies
\[
 |G^\pm(r,s)-M(r,s)|
 \ll e^{-\min(r,s)}W(r,s)+\frac{e^{-\kappa(r+s)/2}}{rs},
 \qquad
 \boxed{\ \|G_R^\pm-M_R\|_{\mathrm{HS}}\le C e^{-R}\ }.             \tag{4a}
\]
Indeed \(\delta\le e^{-\min(r,s)}\), and \((1+\log^2(1/\delta))/(rs)\) is bounded. Integrating the square of the first error on \(s\ge r\ge R\) costs \(O(e^{-2R})\) by the decay of \(W(r,s)\). The second term costs less. In particular \(G_R^\pm\succeq-Ce^{-R}I\). Any negative eigenvalues have squared sum \(O(e^{-2R})\), with multiplicities. The negative spectrum away from zero is discrete by compact perturbation of \(M_R\succeq0\), and on each normalized negative eigenvector its eigenvalue magnitude is bounded by the norm of the error applied to that vector.

**Positive subspace and its coupling.** Choose \(0<b<w(0)\) and \(X=\mathbf1_{[b,\infty)}(M_R)L^2(R,\infty)\), with orthogonal projection \(\Pi\). Then
\[
 G_R^\pm|_X\succeq(b-Ce^{-R})I\ \text{as a quadratic form},\qquad
 \|(I-\Pi)G_R^\pm\Pi\|\le Ce^{-R}.                                \tag{5}
\]
For sufficiently large \(R\) this subspace has infinite dimension. A unit smooth bump dilated to sufficiently large width has \(W_R\)-energy bigger than \(b\) by a fixed margin, since its whole-line Fourier energy concentrates at zero. Translate disjoint copies into the half-line with a common gap large enough that the sum of the absolute mixed entries in each row is less than half that margin. Exponential decay of \(W\) gives this uniformly in the number of copies. Now \(\|M_R-W_R\|=O(1/R)\) by (4) and (4a), so the spectral theorem gives the assertion. Eliminating \(X\) in a Schur complement costs at most \((Ce^{-R})^2/(b-Ce^{-R})\) on \(X^\perp\) when \(b>Ce^{-R}\).

An explicit sufficient condition on a profile is \(f\in H^1_0(R,\infty)\), \(\|f'\|_2\le T\|f\|_2\). Extension by zero and Plancherel put at least \(3/4\) of its squared Fourier norm in \([-2T,2T]\). Its exact energy is therefore at least \((\tfrac34\min_{|\xi|\le2T}w(\xi)-C/R)\|f\|_2^2\). This holds also for \(T=c\log R\), \(0<c<1/(2\pi)\), with a positive lower coefficient for large \(R\), by Stirling's formula. Thus one can allow progressively faster oscillations of the coefficients.

## Finite derivative polynomials at the same point

Here is a discrete consequence of (4a) whose lower bound permits gaps tending to zero *within one infinite sequence*. Take \(A=16\pi^2\), \(r_1\ge R\) and \(r_{j+1}-r_j\ge A/(1+r_j)\). For either parity, every finite set of complex coefficients satisfies
\[
 \left[\sum_j c_j e_{r_j}^\pm,\sum_j c_j e_{r_j}^\pm\right]
 \ \ge c_0\sum_j w_j|c_j|^2,\qquad
 w_j=\frac{e^{-r_j/8}}{(1+r_j)^3} .                               \tag{6}
\]
To see this let \(H_{ij}=\operatorname{sech}((r_i-r_j)/2)\) on a finite subset. This is the normalized Cauchy matrix on \(x_j=e^{-r_j}\). Its inverse satisfies
\[
 |(H^{-1})_{ij}|=p_i p_j H_{ij},\quad
 p_i=\prod_{j\ne i}\coth(|r_i-r_j|/2).
\]
The formula follows by taking the cofactors in the Cauchy determinant for \(1/(x_i+x_j)\) and normalizing the diagonal. Hence \(H\succeq\operatorname{diag}((p_i^2\sum_j H_{ij})^{-1})\) by bounding the inverse form using \(2|uv|\le |u|^2+|v|^2\) and inverting.

Within distance \(r_i\) of \(r_i\) the gaps are at least \(A/(1+2r_i)\). On each side compare the decreasing sum of \(\log\coth(x/2)\) with its integral \(\pi^2/4\), obtained from \(2\sum_{n\ {\rm odd}}e^{-nx}/n\). Beyond this neighborhood the local count on a unit interval at \(y\) is \(O(1+y)\) and the summand decays exponentially. Thus \(\log p_i\le(\pi^2/(2A))(1+2r_i)+O(1)\), and \(\sum_j H_{ij}\ll1+r_i\). This gives \(H\succeq c\,\operatorname{diag}(e^{-r_i/8}/(1+r_i))\). The Schur product with \(H^{\circ(\kappa-1)}\) preserves the bound since that matrix is positive by the same beta integral and has unit diagonal. In the Laplace Gram, \(\omega(x)\ge x^{\kappa-1}\). The Gram of this smaller density is a constant times \(H^{\circ\kappa}\) conjugated by \(\operatorname{diag}(\delta_i^{-\kappa/2}/d(t_{r_i}))\), whose entries are comparable to \(1/r_i\). Hence \(M\succeq c\,\operatorname{diag}(w_i)\) on the sequence. The absolute row sum of the error in (4a) is \(O((1+r_i)e^{-r_i/2})\). For \(|r_j-r_i|\le r_i/2\) use \(\min(r_i,r_j)\ge r_i/2\) and the local count, and outside use the exponential decay of \(W\) with \(\kappa/4>1/2\). The row error is absorbed in \(cw_i/2\) for large \(R\). This proves (6) independently of rank.

For each such sequence one can replace **each** \(e_{r_j}^\pm\) in (6) by a single finite Taylor polynomial in derivatives of \(b\) at zero, of the same parity, and retain half the lower bound simultaneously for all coefficients. Here it matters that the infinite sequence is fixed before choosing its cutoffs. For every \(\rho<a\),
\[
 \sup_{|u|\le\rho,\ |t|<a}|L(u,it)|<\infty.                        \tag{7}
\]
Shift the integration ray by \(-i\eta\,\operatorname{sgn}t\), \(0<\eta<(a-\rho)/2\). Both kernels on the shifted ray are in closed substrips. On the connecting segment the factor with purely imaginary argument is bounded by the odd-cusp estimate (1). For each \(j\) take the Taylor truncation of \(e_{r_j}^\pm/\sqrt{w_j}\). Choose its degree so its error \(h_j\) has ambient norm \(\le\epsilon 2^{-j}\) and \(\sup_{|t|<a}|[h_j,b_{it}]|\le\epsilon 2^{-j}\). Holomorphic norm convergence proves the first assertion; for the second, use (7) and a Cauchy circle of radius strictly between \(t_{r_j}\) and \(a\). The mixed error matrix against the scaled original sequence has entries bounded by \(2\epsilon 2^{-j}/(d(t_{r_k})\sqrt{w_k})\). The latter sequence in \(k\) is square summable by (1) and the local count. Both this matrix and the error-error matrix therefore have arbitrarily small operator norm. Rescaling each polynomial proves the claim. This supplies a positive subspace of the original finite jets with unbounded derivative order and unrestricted complex mixing on that subspace.

## Cutoff theta tests and deflated probes

All pairings above use the mixed form of Log 45. The images of \(D_0(\chi_M k)\) and their odd derivatives tend to zero in the positive ambient norm. Thus every fixed finite combination constructed here pairs to zero in that limit. At a fixed node \(z\),
\[
 b_{it}(z)=e^{zt}\left(b_0(z)-\int_0^{it}k(w)e^{izw}\,dw\right)=O_z(1)
\]
uniformly for \(|t|<a\) by (1). A deflated atom therefore couples to \(e_r^\pm\) by \(O_z(e^{-\kappa r/2}/r)\). More quantitatively, if the compact profiles \(f_\pm\) give a vector \(h=\sum_\pm\int_R^\infty f_\pm(r)e_r^\pm dr\) with \(|h(z)|\ge1/2\), Cauchy–Schwarz gives
\[
 \|f_+\|_2^2+\|f_-\|_2^2\gg_z R^2 e^{\kappa R}.                  \tag{7a}
\]
This applies even at a real zero. At a hypothetical nonreal conjugate pair, the deflated difference has limiting energy \(-2m\), where \(m\) is the common multiplicity. The proven estimates permit such a vector outside the positive subspace. The theta-null and deflated limits use the genuine zero divisor and assume no spectral reality. [Log 44, cutoff and single-node tests](44_joint_prime_pairs_and_theta_tests.md)

## The first failed comparison

The sufficient strengthening \(G_R^\pm\succeq cM_R\), for fixed \(R\) and any \(c>0\) on *all* coefficient profiles, is false in each parity. To prove this, approximate finite point masses inside \((R,\infty)\) by compact profiles in the continuous kernels. A positive reference feature for \(M\) is
\[
 v(t)(x)=\sqrt{\omega(x)}\,e^{-(a-t)x}/d(t)\quad (x>0).
\]
Both \(e^\pm(t)=(b_{it}\pm b_{-it})/(\sqrt2\,d(t))\) and \(v(t)\) are real analytic as Hilbert vectors on \((-a,a)\), and \(D(t)>0\) everywhere there. The closed span of the joint vectors on any open subinterval contains the joint vectors on all of \((-a,a)\) by the identity theorem. The proposed comparison would therefore hold on the pair \(t,-t\) for any \(0<t<a\). But \(e^\pm(-t)=\pm e^\pm(t)\), while \(v(t),v(-t)\) are independent exponentials. Taking their difference in even parity or sum in odd parity gives zero exact energy and strictly positive reference energy. This disproves the relative comparison even for profiles in the original interval.

**Matching the parity of the reference still fails.** Replacing \(v(t)\) by \(v(t)\pm v(-t)\) gives a positive Gram of the correct parity. It retains (4a), since the additional unnormalized Laplace integrals have decay parameter at least \(a\) for \(t,v\) sufficiently close to \(a\). Suppose the exact form dominated a positive multiple of this corrected Gram. Multiply each feature by \(d(t)\). The two unnormalized feature families extend holomorphically to \(|\Re t|<a\), so the joint-span argument gives the same inequality at \(t=iY\), \(Y>0\). The exact vector there is \((b_{-Y}\pm b_Y)/\sqrt2\), which tends to zero in the positive ambient norm by the modular tails. The reference norm squared tends to \(2\int_0^\infty \omega(x)e^{-2ax}dx>0\), by the Riemann–Lebesgue lemma applied to \(|e^{iYx}\pm e^{-iYx}|^2\) against that density. Thus even the parity-corrected Gram cannot be extracted as a positive summand with a fixed coefficient.

There is also a direct check on extracting the actual positive lattice diagonal that produced (1). Write \(k_n\) for the full \(n\)-th Gaussian-polynomial summand of \(k\). The proposed diagonal square uses the holomorphic feature \((\sqrt{2s}\,k_n(s+u))_{n\ge1}\) in \(\ell^2_n L^2(ds)\). If a fixed positive multiple could be extracted from every origin jet in one parity, the joint closed-span argument would give the same comparison on \(b_M\pm b_{-M}\). Their exact energy tends to zero by the two theta tails. The diagonal square on the same combination is \(\gg M\) already from \(n=1,\ s=M+t\) on a compact interval where \(k_1(t)\ne0\); there \(k_1(t+2M)\to0\) uniformly. This witness keeps the infinite diagonal and applies in both parities.

The unresolved inequality, writing \(G=G_R^\pm\) and \(\Pi_\perp=I-\Pi\), is
\[
 \Pi_\perp G\Pi_\perp \ \succeq\
 (\Pi_\perp G\Pi)\,(\Pi G\Pi|_X)^{-1}\,(\Pi G\Pi_\perp)
 \quad\text{on }X^\perp .                                           \tag{8}
\]
For any fixed sufficiently large \(R\), proving this in both parities would suffice. Approximation of point masses, holomorphy in \(t\), and Taylor expansion at zero would then give every fixed-point jet matrix. Estimate (4a) permits negative energy of order \(e^{-R}\|f\|_2^2\). Equation (5) bounds the coupling but gives no sign on this complement. Compact coefficient profiles can approximate any fixed deflated probe for **each** \(R\) by the same density argument. But (7a) shows that the absolute error allowance \(Ce^{-R}(\|f_+\|_2^2+\|f_-\|_2^2)\) then grows at least as fast as a constant times \(R^2 e^{7R/2}\). Taking \(R\) to infinity cannot establish the required sign by this estimate.
