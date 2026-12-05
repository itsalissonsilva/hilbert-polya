# Log 60. Equality in the exterior theta energy

## Verdict

Exact exhaustion for the zeta Weil form at a finite radius remains open. We prove that a hypothetical equality would be attained, classify which parities could attain it, and obtain a signed arithmetic consequence immediately outside the interval. If $d$ is the full endpoint nullity and $f$ is any endpoint null vector, the $L^2$ norm of the residual of the prime equation on exterior strips of width $\varepsilon$ is at least $c_R\varepsilon^d\|f\|_2$. Every parity attaining equality acquires negative directions on every enlargement. Thus the lowest energy could not touch zero and then remain nonnegative.

These are implications of a hypothetical first loss of coercivity. The argument uses the prime-side distribution and zeros of **test transforms**. It supplies no unconditional global operator. [Log 59](59_suzuki_continuation_and_the_signed_surplus.md) · [Suzuki, local form and compact resolvent](https://arxiv.org/html/2611.33001v1#S2.SS1)

## 1. When the supremum is attained

Let $I=(-R,R)$, let $Q_R(f,g)=W(f*\widetilde g)$, and suppose $R$ is a first endpoint. Thus $Q_R\ge0$ and $E=\ker A_R$ has finite dimension $d\ge1$. Put $M(f)=\widehat f(i/2)=\int e^{-x/2}f(x)\,dx$ with Fourier convention $e^{izx}$. Fix a parity $\eta=\pm1$. In the notation of Log 59, $v$ and $e$ are the interior and exterior parts of a theta null function, $m=M(v)\ne0$, and $b_R$ is the exterior prime and gamma contribution paired with an interior zero-moment correction. The exact identities are

$$
Q_R(v,v)=Q(e,e),\qquad Q_R(v,g)=\langle b_R,g\rangle\quad(M(g)=0).
$$

Here $Q_R(v,v)>0$. Otherwise positivity would make the second pairing zero for all such $g$, contradicting the nonzero logarithmic edge term of $b_R$ in Log 59. At the semidefinite endpoint one takes the supremum defining the correction energy over $Q_R(g,g)>0$; a null correction pairs to zero with $v$. [Theta null identity](51_prime_side_theta_schur_complement.md) · [Exterior pairing](59_suzuki_continuation_and_the_signed_surplus.md)

If $E$ contains a vector of this parity with $M(f)=1$, put $g=v-mf$. Then $M(g)=0$ and

$$
Q_R(g,g)=Q_R(v,v)=\langle b_R,g\rangle .
$$

This $g$ attains the exterior energy. Approximating $f$ by same-parity interior smooth tests and renormalizing the moment also makes the margin tend to zero from smaller radii. Conversely, if $M$ vanishes on the null space in this parity, the spectral gap $\gamma_R>0$ on $E^\perp$ gives $Q_R(f,f)\ge\gamma_R/\|M\|^2$ whenever $M(f)=1$. This lower bound applies throughout the smaller intervals.

In fact **every parity present in $E$ contains a vector with nonzero moment**. If a null transform $F$ vanishes at a nonreal $w$, reflecting that zero gives another null transform. The reflection preserves $|F|$ on the real axis, hence every term of the exact autocorrelation. Subtracting the original transform and dividing by $w-\bar w$ gives $F(z)/(z-w)$ in the Fourier image $\widehat E$. Paley–Wiener gives the same support bound, and the logarithmic form norm is finite. For a parity vector, a zero at $i/2$ comes with one at $-i/2$. Dividing successively at these two points preserves parity after the pair of divisions. Finitely many repetitions produce a vector with nonzero moment.

## 2. Structure forced on an equality vector

There is an entire function $B$ of fixed parity, all of whose zeros are real and simple, for which

$$
\widehat E=B\,\mathbb C[z]_{<d}.
$$

To see the polynomial structure, fix $w=i/2$ and choose $H\in\widehat E$ with $H(w)=1$. The preceding division property makes $T F=(F-F(w)H)/(z-w)$ an endomorphism of $\widehat E$. For a column of basis functions $\mathbf F(z)$ and its corresponding constant matrix $D$, this gives

$$
(I-(z-w)D)\mathbf F(z)=\mathbf F(w)H(z).
$$

Taking the adjugate expresses the basis functions as $B(z)$ times polynomials of degree less than $d$, initially with $B=H/\det(I-(z-w)D)$ meromorphic. The $d$ polynomials are independent and span the entire polynomial space of degree less than $d$. In particular $B$ is itself a linear combination of the basis functions and is entire. If $B$ had a nonreal zero $w'$, division would put $B/(z-w')$ in $B\,\mathbb C[z]_{<d}$, which is impossible. Reflection invariance gives $B(-z)=P(z)B(z)$ with $P(z)P(-z)=1$, hence $B$ is even or odd.

A multiple **real** zero is excluded by the mixed prime-side identity. If $B=(z-r)^2H_1$ for real $r$, put $G=(z-r)H_1$. Both $G$ and $H_1$ are supported form-domain transforms by Paley–Wiener and the real-axis logarithmic norm. On the real axis $|G|^2=B\overline{H_1}$. Their inverse transforms therefore have identical autocorrelation and mixed correlation, respectively. Thus $Q_R(G,G)=Q_R(B,H_1)=0$, writing transforms for their inverse images. This would put $B/(z-r)$ in $\widehat E$, the same contradiction.

If $d=1$, exactly the parity of $B$ can exhaust the energy. If $d\ge2$, $B$ and $zB$ give exhaustion in both parities. This classifies the alternatives at a first endpoint without asserting that either occurs.

The simple zeros give a positive estimate at the putative endpoint. For each zero $r$ put $G_r=B/(z-r)$, which has positive energy by the polynomial classification. If $F(r)=0$, the mixed autocorrelations give $Q_R(F,G_r)=Q_R(F/(z-r),B)=0$. Subtracting $F(r)G_r/B'(r)$ from any $F$ gives that same vanishing at $r$. Consequently the $G_r$ for distinct zeros are mutually orthogonal and Bessel's inequality gives

$$
Q_R(F,F)\ge \sum_{B(r)=0}\frac{Q_R(G_r,G_r)}{|B'(r)|^2}|F(r)|^2 .
$$

These frequencies are zeros of the hypothetical generator $B$. Every null transform vanishes at them, so this estimate is consistent with exhaustion.

## 3. The prime equation must fail immediately outside the interval

Let $f\in E$ and put $S=W*f$. The weak eigenvalue equation gives $S=0$ on $I$. For a parity vector with $M(f)=1$ the **actual right exterior residual** for $x>R$ is

$$
S(x)=e^{x/2}+\eta e^{-x/2}
-\int_{-R}^R \frac{e^{-(x-y)/2}}{1-e^{-2(x-y)}}f(y)\,dy
-\sum_{|x-\log n|\le R}\frac{\Lambda(n)}{\sqrt n}\,f(x-\log n)
\quad\text{a.e.}
$$

The first exponential term of the gamma kernel integrates to $\eta e^{-x/2}$, cancelling the second pole term exactly. All prime terms in this formula are retained. [Suzuki, equation (1.2)](https://arxiv.org/html/2611.33001v1#S1)

The residual belongs to $L^2$ on the exterior strips **up to their common edge with $I$**. In variables $x=R+t,\ y=R-s$, the singular part of the gamma kernel is $1/[2(t+s)]$. The operator with kernel $1/(t+s)$ on the positive half-line is $L^2$-bounded by the Schur test with weight $s^{-1/2}$, since $\int_0^\infty s^{-1/2}/(s+t)\,ds=\pi t^{-1/2}$. The remaining kernel on a bounded strip is bounded, and there are only finitely many prime translations. There is no hidden boundary delta in $S$. Locally the gamma multiplier, of logarithmic growth, sends $L^2$ into $H^{-\alpha}$ for every $\alpha>0$. The other local terms are $L^2$. For $0<\alpha<1/2$, no nonzero distribution supported on the two endpoints belongs to $H^{-\alpha}$.

**Quantitative bound.** For all sufficiently small $\varepsilon>0$ and every $f\in E$,

$$
\|W*f\|_{L^2(R<|x|<R+\varepsilon)}
\ \ge\ c_R\varepsilon^d\|f\|_2. \tag{1}
$$

For a parity vector each of the two strips has exactly half the squared norm. In particular (1) controls arbitrary combinations of equality vectors.

For the proof put $\delta=\varepsilon/2$, $b=R+\delta$. The $(d+1)$-st eigenvalue of $A_b$ is at least $\gamma_R/2$ for all sufficiently small $\delta$. Otherwise choose $d+1$ orthonormal low-energy eigenvectors on a sequence of shrinking enlargements. On the fixed interval $(-R-1,R+1)$ their shifted form norms are bounded. Compactness gives strongly convergent subsequences in $L^2$ whose orthonormal limits are supported in $[-R,R]$. Lower semicontinuity applied to every linear combination gives a $(d+1)$-dimensional subspace at $R$ with energy at most $\gamma_R/2$ times its squared norm, contradicting the gap on $E^\perp$.

Take $d+1$ centered translates of $f$ with step $h=2\delta/d$. Choose coefficients of squared sum one so their combination $Tf$ misses the first $d$ eigendirections of $A_b$. Every translate belongs to the operator domain on $(-b,b)$: its weak image is the translated $S$ restricted to that interval, which is $L^2$ by the edge estimate. The translation-polynomial inequality of Log 59, with $N=\lfloor2b/h\rfloor+1$, gives $\|Tf\|_2\ge(2N)^{-d}\|f\|_2$. Hence

$$
\tfrac12\gamma_R(2N)^{-d}\|f\|_2
\le \|A_b Tf\|_2
\le \sqrt{d+1}\,\|S\|_{L^2(R<|x|<R+2\delta)}.
$$

The last step uses the vanishing on $I$, the distributional translation identity, and the coefficient bound. This proves (1). [Log 59, translation-polynomial bound](59_suzuki_continuation_and_the_signed_surplus.md)

**Sign on the enlarged interval.** Let $f_1,\ldots,f_{d_\eta}$ be a basis of the endpoint kernel in one parity. By (1) their exterior residuals on any surrounding open strips are linearly independent. There exist smooth tests $\psi_j$ of that parity supported in the strips with $Q(f_i,\psi_j)=\delta_{ij}$. On the joint span the Gram matrix is $\left(\begin{smallmatrix}0&I\\I&C\end{smallmatrix}\right)$ with $C$ Hermitian. Completing the square in the cross term gives $d_\eta$ negative and $d_\eta$ positive directions. For small enlargements the gap at the $(d+1)$-st eigenvalue, together with the count in both parities, shows that exactly $d_\eta$ eigenvalues have become negative in that parity and none remain at zero.

Even the size of the **lowest** eigenvalue has a signed bound on both sides. Write $\lambda_b=\inf\sigma(A_b)<0$ and use the nonnegative form $Q_b-\lambda_b\|\cdot\|_2^2$. Each translate used above has shifted energy $-\lambda_b\|f\|_2^2$. Their combination misses the first $d$ eigenvectors, so

$$
\tfrac12\gamma_R(2N)^{-2d}\|f\|_2^2
\le Q_b(Tf,Tf)-\lambda_b\|Tf\|_2^2
\le(d+1)(-\lambda_b)\|f\|_2^2 .
$$

Together with the unnormalized estimate for $\|f\|_2=1$ in Log 59, this gives $\lambda_{R-\delta}\ge c_R\delta^{2d}$ and $\lambda_{R+\delta}\le-c'_R\delta^{2d}$ for sufficiently small $\delta>0$. The constants may depend on the hypothetical endpoint.

## 4. Where the exclusion attempt stops

An equality vector would be impossible if its exterior residual in (1) were $o(\varepsilon^d)$ along any sequence $\varepsilon\downarrow0$. For example, local $H^d$ regularity of $S$ across both edges would give this: $S$ vanishes inside, so successive integration from the edge bounds its exterior norm by $\varepsilon^d$ times the $L^2$ norm of its $d$th derivative on the shrinking strips. That derivative norm tends to zero. In fixed parity one edge suffices.

There is also a direct exclusion for smooth candidates. If the zero extension of $f$ and its first $d$ derivatives belong to the logarithmic form domain, differentiating $W*f=0$ on $I$ puts $f,f',\ldots,f^{(d)}$ in $E$. They are independent for a nonzero compactly supported $f$: a linear relation gives a polynomial times $\widehat f$ identically zero. This contradicts $\dim E=d$.

For a general equality candidate the gamma estimate above yields only $L^2$ across the edge, and a prime shift samples $f$ at interior points without improving its regularity. Even a normalized parity test that is constant up to its right endpoint with value $c\ne0$ gives an exterior gamma term $-\tfrac12 c\log(1/(x-R))+O_R(1)$ for a bounded piecewise-constant choice of test. Such a test illustrates the failure of an automatic smoothness estimate on the form domain; it does not satisfy the null equation. The missing step is a cancellation estimate using that interior equation to beat (1), or a separate contradiction for a rough null vector of the classified form. The exterior lower bound and the ensuing negative directions are compatible with exact exhaustion at $R$.
