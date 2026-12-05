# A prime-side construction of the theta form and bounds for its Schur complement

**Verdict.** The exact arithmetic kernel gives a positive Gram and a signed boundary integral. After eliminating precisely the high-energy block of Log 47, the even Schur complement is bounded below by $-C_b R^{-2}\exp(-9R/2-c e^R)I$. In odd parity, at most one direction can fall below $-C_b R^{-2}\exp(-13R/2)$. These bounds hold on the full coefficient space. The signs of the two exact Schur complements remain open in this construction.

## 1. Recover the mixed kernel from the primes

Write $D_0=-\partial^2+1/4$, $a=\pi/4$, and $M(y)=\int_{\mathbb R}e^{yu}k(u)\,du=\xi(1/2+y)$. The even theta kernel in this normalization is strictly positive on the real axis. For $u\ge0$ its summands are $e^{u/2}(4Y^2-6Y)e^{-Y}$ with $Y=\pi n^2 e^{2u}$. It and all its derivatives decay doubly exponentially on every closed horizontal substrip of $|\Im u|<a$.

Define the one-sided distribution $A$ by

$$
\begin{aligned}
A(h)={}&-\tfrac12(\gamma_{\rm E}+\log\pi)h(0)
+\int_0^\infty\frac{e^{-2l}h(0)-e^{-l/2}h(l)}{1-e^{-2l}}\,dl\\
&+\int_0^\infty 2\cosh(l/2)h(l)\,dl
-\sum_{n\ge2}\frac{\Lambda(n)}{\sqrt n}h(\log n).
\end{aligned} \tag{1}
$$

Its symmetrization $W=A+\check A$ is the full prime-side Weil distribution, with both pole terms included. On $D_0C_c^\infty$ they vanish. For $y>1/2$ and $z=1/2+y$, the digamma integral and the absolutely convergent Euler product give

$$
A(e^{-y l})=\frac1z+\frac1{z-1}-\tfrac12\log\pi
+\tfrac12\psi(z/2)+\frac{\zeta'(z)}{\zeta(z)}
=\frac{M'(y)}{M(y)}.
$$

Taking the bilateral Laplace transform in $u$ now gives the two physical identities

$$
A_l k(u+l)=u k(u),\qquad A_l k(u-l)=-u k(u). \tag{2}
$$

Indeed the transform with weight $e^{yu}$ on the left of the first identity is $M(y)A(e^{-y l})=M'(y)$. For the difference at $l=0$ use the first derivative of $k$, and for $l\ge1$ use absolute convergence with $e^{-yl}$. These estimates also give uniqueness on the open half-plane of convergence. Evenness gives the second identity. In particular $W*k=0$, including under translations and differentiation. [Digamma integral](https://dlmf.nist.gov/5.9.E16) · [Prime-side normalization in Log 39](39_global_operator_audit.md)

Set $F_u(s)=\mathbf1_{s\ge0}k(s+u)$. For half-line inputs $f,g$, the value of $Q(f,g)=W(f*\widetilde g)$ is the integral over $s\ge0$ of

$$
(A_l f(s+l))\overline{g(s)}+f(s)\overline{A_l g(s+l)}.
$$

Equation (2) therefore gives $Q(F_u,F_v)=L(u,\bar v)$ for arbitrary parameters in the strip. This identity retains all cross terms after integration.

**Density and null tests.** Fix $B>1/2$ and use the half-line space $V$ with norm $\|e^{Bs}f\|_{H^1(0,\infty)}$, extending functions by zero in the pairing. The positive-lag correlation is bounded by $e^{-Bl}\|f\|_V\|g\|_V$, and its difference from its value at zero is $O_B(l)\|f\|_V\|g\|_V$ for $0<l<1$. Use translation and the fundamental theorem of calculus on the half-line. Thus (1) makes $Q$ continuous on $V$. The theta family is holomorphic in $V$ on the strip. Its closed linear span for real $u$ contains $e^{-ys}$ for every $y>B$, by the convergent vector integral $\int e^{yu}F_u\,du=M(y)e^{-ys}$ and $M(y)>0$. For $u<0$, $\|F_u\|_V=O_B(e^{-Bu})$ by shifting the integral defining its norm. Positive $u$ gives double-exponential decay.

These exponentials are total. Multiplication by $e^{Bs}$ reduces this assertion to the span of $e^{-ps}$, $p>0$, in ordinary $H^1(0,\infty)$. For an orthogonal vector $w$, integration by parts gives $(1-p^2)\int_0^\infty \bar w(s)e^{-ps}ds+p\bar w(0)=0$. Set $p=1$ first and use Laplace uniqueness. Every compact test can be translated into the half-line. Reflection $L(-u,-v)=L(u,v)$ follows by shifting the lower endpoint and using evenness in the real integral, then analytic continuation. The two parities are consequently orthogonal for $Q$. In each parity, continuity and the holomorphic identity theorem propagate positivity from finite cusp combinations on any open parameter interval to the span of the entire parity family. Positivity of the integral operator on profiles gives finite combinations by approximating point masses. These observations give the dense-span implication using physical test functions throughout.

For smooth cutoffs $\chi_N$ as in Log 44, $D_0(\chi_N k)$ and its derivative converge in both exponentially weighted whole-line $H^1$ tails to $D_0 k$ and its derivative. Pairing any such error by $W$ against a fixed smooth compact or rapidly decaying test tends to zero. This follows from (1), exponential correlation decay, and the small-lag difference estimate. Equation (2) annihilates the limits. In particular the cutoff tests have Weil energy tending to zero. Conversely every finite-cutoff deflated test of Log 44 is a smooth compact test and is covered by the density argument after translation. No estimate below compares its energy to the norm of coefficients needed to synthesize it. [Test functions in Log 44](44_joint_prime_pairs_and_theta_tests.md)

## 2. The exact signed boundary integral

Put $h(t)=k(it)$ for $|t|<a$. It is real and even. Extend it by zero to a real function $h_0$ on the whole line. The Jacobi transformation at the cusp $-1$ represents the theta series using the shifted lattice $\mathbb Z+1/2$. There is no constant Gaussian term. Differentiating that representation gives $|h^{(j)}(t)|\le C_j(a-|t|)^{-C_j}\exp[-c_j/(a-|t|)]$ near the endpoints for each fixed $j$. Thus $h_0\in C_c^\infty$. This is the arithmetic input to the size of the boundary term. [Jacobi transformations](https://dlmf.nist.gov/20.7.viii) · [Log 47, estimate (1)](47_modular_cusp_and_fixed_point_jets.md)

The full-line Gram

$$
H(t,v)=\int_{\mathbb R}|s|\,k(s+it)\overline{k(s+iv)}\,ds
$$

is positive. The exact difference is

$$
L(it,-iv)=H(t,v)+B(t,v),\qquad
B(t,v)=\frac{t-v}{2}\int_v^t h(w)h(t+v-w)\,dw. \tag{3}
$$

To see the sign, set $m=(t+v)/2$, $c=(t-v)/2$, and $I=\int_0^\infty k(s+it)k(s-iv)ds$. Reflection makes $H$ twice the real part of the positive-half-line integral with weight $s$. The integrated kernel $L(it,-iv)$ is real by reflection and conjugation. Its difference from $H$ is $-(t-v)\Im I$. Shifting the ray by $ic$ in $I$ gives $\Im I=-\int_0^c h(m+y)h(m-y)dy$, including the orientation for negative $c$. This proves (3).

For $0<t,v<a$, reflection about $(t+v)/2$ in the boundary integral gives a more useful exact formula,

$$
B(t,-v)=\int_0^{t+v}s\,h(t-s)h(v-s)\,ds .
\tag{4}
$$

Use the positive Gram $D(t,v)=\langle V_t,V_v\rangle_{L^2(0,\infty)}$ with $V_t(s)=\sqrt{s}\,h_0(t-s)$. It extends the upper endpoint in (4) to infinity. If $\delta=\max(a-t,a-v)$ is small, the tail lies in $[t+v,a+\min(t,v)]$. Each nonzero factor there is within $\delta$ of the negative cusp. In (3) for $B(t,v)$ both factors are within $\delta$ of the positive cusp. Hence

$$
|B(t,v)|+|B(t,-v)-D(t,v)|\le C e^{-c/\delta}. \tag{5}
$$

The contour identity itself is valid for more general even analytic kernels. The estimate (5) uses the flatness of this specific theta kernel.

## 3. Bounds after the Schur elimination

Use the exact split of Log 47. Put $\kappa=9/2$, $t_r=a-e^{-r}$, $d_r^2=L(it_r,-it_r)$, $r\ge R$, and $P=\mathbf1_{[b,\infty)}(M_R)$ for a fixed $0<b<w(0)$ and the positive Laplace Gram $M_R$ defined there. Set $X=\operatorname{ran}P$, $Y=X^\perp$. For a bounded self-adjoint $C$ with $P C|_X$ coercive, write $S_C$ for its Schur complement on $Y$. Its quadratic form is $\inf_{x\in X}\langle C(y+x),y+x\rangle$.

Let $H_R^\pm$ have kernels $(H(t_r,t_s)\pm H(t_r,-t_s))/(d_r d_s)$, positive by parity projection. Let $D_R$ have kernel $D(t_r,t_s)/(d_r d_s)$. For $G_R^\pm$ use the same parity normalization with $L$ as in Log 47. Equations (3)–(5) give

$$
G_R^\pm=H_R^\pm\ \pm D_R+E_R^\pm,\qquad
\|E_R^\pm\|_{\rm HS}\le C R^{-2}e^{-\kappa R-c e^R}. \tag{6}
$$

Indeed $d_r\asymp r e^{\kappa r/2}$ by the integrated theta estimate of Log 47, $\delta\le e^{-R}$, and $\int_R^\infty d_r^{-2}dr\ll R^{-2}e^{-\kappa R}$. The same integral bounds $\|D_R\|_1$ up to an absolute factor since $\sup_t\|V_t\|<\infty$. This proves boundedness of $H_R^\pm$ using the boundedness of $G_R^\pm$. The latter have bounded norm uniformly in $R$, and their $X$ blocks are at least $b/2$ for large $R$ by (4a) of Log 47. The same assertions hold for $H_R^\pm$.

**Even parity.** Put $G=G_R^+$, and let $T_Gy=y-(PG|_X)^{-1}PGy$ be its minimizing lift. Then $\|T_G\|\ll_b1$. Evaluate (6) at this lift and use the positivity of $H_R^++D_R$. For every $y\in Y$,

$$
\boxed{\ \langle S_{G_R^+}y,y\rangle
\ge-C_b R^{-2}e^{-\kappa R-c e^R}\|y\|^2.\ } \tag{7}
$$

There is an exact witness against simply declaring the discarded remainder positive. At $t=v$ its unnormalized diagonal is $-\int_{2t}^{a+t}s\,h(t-s)^2ds<0$ for every $0<t<a$. Nonvanishing follows from analyticity in the open interval and $h(0)=k(0)>0$. The positive Gram would have to absorb this loss even on one probe.

**Odd parity.** Project $V_t$ onto the unit vector $e=V_a/\|V_a\|$. Define $v_R(r)=\langle V_{t_r},e\rangle/d_r$. Since the compactly supported smooth function $h_0$ has a bounded translation derivative in the weighted norm defining $V_t$, $\|(1-e\otimes e)V_{t_r}\|\le C e^{-r}$. It follows that

$$
D_R=v_R\otimes v_R+D_R^\perp,\qquad
0\le D_R^\perp,\qquad \|D_R^\perp\|_1\ll R^{-2}e^{-(\kappa+2)R}.
$$

For $H=H_R^-$ and $G=G_R^-$ put $\Delta=G-H$, $T_Hy=y-(PH|_X)^{-1}PHy$ and $q_R=T_H^*v_R$. Completing the square around $T_Hy$ gives the exact identity

$$
S_G=S_H+T_H^*\Delta T_H-
 (P\Delta T_H)^*(PG|_X)^{-1}(P\Delta T_H).
$$

By (6), $\|\Delta\|\ll R^{-2}e^{-\kappa R}$, so the last term is smaller than the bound on $D_R^\perp$. Consequently

$$
\boxed{\ S_{G_R^-}=S_{H_R^-}-q_R\otimes q_R+
 O_b(R^{-2}e^{-(\kappa+2)R})\quad\text{in operator norm}.\ } \tag{8}
$$

Here $S_{H_R^-}\ge0$. In all of $Y$ the lower bound is $-C_bR^{-2}e^{-\kappa R}I$. On $q_R^\perp$ it improves to $-C_bR^{-2}e^{-(\kappa+2)R}I$. The min–max principle gives the claimed count of at most one direction below the latter threshold.

**The failed absorption in odd parity.** No inequality $H_R^-\succeq c_0D_R$ holds for any $c_0>0$, even at one sufficiently large fixed $R$. Choose an interior interval $I\Subset(0,a)$ with $\int_I s h(s)^2ds>0$, and put $\eta(s)=\mathbf1_I(s)\sqrt{s}\,h(s)$. On a cusp interval, the scalar component $\lambda(t)=\langle V_t,\eta\rangle$ equals $\int_I s h(t-s)h(s)ds$. This last expression is analytic along the connected interval $0\le t<a$, and $\lambda(0)>0$. The unnormalized odd feature for $H^-$ is $\Phi_t(s)=\sqrt{|s|/2}\,[k(s+it)-k(s-it)]$. It is holomorphic for $|\Re t|<a$ and $\Phi_0=0$. The hypothesized domination, first on approximate point masses and then on their finite combinations, would make $\Phi_t\mapsto\lambda(t)$ a bounded linear functional on their span. Continuing that functional along the interval gives $0=\lambda(0)$, a contradiction. The same obstruction applies after eliminating $X$ if one asks $S_H\succeq c_0 T_H^*D_R T_H$. Indeed the coercive $X$ block already controls the $D_R$-energy of the $X$ component in the decomposition $x+T_Hy$. The triangle inequality for $D_R^{1/2}$ would give the impossible domination on the full space.

The exact first missing inequalities are $S_{G_R^\pm}\succeq0$. In particular dropping $E_R^-$ and absorbing the entire $D_R$ into $H_R^-$ cannot prove them. On the even side the explicit negative diagonal shows the need for a relative estimate. Absolute smallness at every $R$ alone permits a persistent negative direction: for example, a negative rank-one kernel made from $h(t_r)^m/d_r$ has superexponentially small norm and a negative direction on every cusp interval, for any positive integer $m$. This example tests the inference from size to sign only.

**One exact parity would suffice.** The demand to solve the two Schur problems separately can be removed using the primes. Let $\mathcal R f(s)=f(-s)$. For real $u$, $\mathcal RF_u=k(\cdot-u)-F_{-u}$ almost everywhere. The full-line theta translate is null by (2). Therefore the positive-parameter parity $F_u+F_{-u}$ represents $F_u-\mathcal RF_u$ in the pairing, and $F_u-F_{-u}$ represents $F_u+\mathcal RF_u$. Positivity on either cusp parity extends to its real-parameter span by section 1. By half-line density, it would give $Q(f\mp\mathcal Rf,f\mp\mathcal Rf)\ge0$ for every $f\in V$, with the upper sign corresponding to the even cusp. To justify reflection in this limit, the opposite-half-line correlation at lag $l$ is $O(|l|)\|f\|_V\|g\|_V$ near zero by the half-line supremum bound and overlap length. At large lags the exponential weights give $O(e^{-B|l|})\|f\|_V\|g\|_V$ by Cauchy–Schwarz.

Take the real even pole-free seed $g=D_0\phi$ of Log 41, its autocorrelation $C=g*\widetilde g$, and $f=T_{v/2}g$ for $v>4$, with $T_hg(s)=g(s-h)$. Write $q=Q(g,g)$ and $B_g(v)=Q(T_vg,g)$. The two energies just obtained are $2(q\mp B_g(v))$. In (1) the pole contribution to $B_g$ vanishes and the correlation vanishes at lag zero. Its support is the translate by $v$ of $[-2,2]$, so the gamma density gives $O_g(e^{-v/2})$. The remaining term is exactly the prime sum of Log 41 with a minus sign:

$$
B_g(v)=-\sum_{n\ge2}\frac{\Lambda(n)}{\sqrt n}C(v-\log n)+O_g(e^{-v/2})
       =-S(v)+O_g(e^{-v/2}).
$$

Thus positivity of the even Schur complement alone would give the eventual lower bound $S(v)\ge-q-O_g(e^{-v/2})$. Odd positivity alone would give the upper bound $S(v)\le q+O_g(e^{-v/2})$. Either is sufficient by the single-seed Laplace argument: the pole of $\zeta$ is canceled, the seed detects every zero to the right of the critical line, and the Laplace transform of a nonnegative tail must be singular at its real abscissa of convergence. This is a conditional deduction from one Schur sign, using no external zero-exclusion result. In particular (7) leaves one decisive question, namely whether the signed even remainder can be absorbed for a single fixed $R$. [Log 41, single-seed proof](41_single_seed_signed_prime_sum.md)

## 4. A global prime-side bound from the same theta null identity

There is a separate way to localize the outstanding sign on the original test space. Define a positive symmetric measure away from zero by

$$
j(dl)=\frac{e^{-|l|/2}}{1-e^{-2|l|}}\,dl+
\sum_{n\ge2}\frac{\Lambda(n)}{\sqrt n}(\delta_{\log n}+\delta_{-\log n})(dl).
$$

Write $P_0(l)=2\cosh(l/2)$, $\pi_k(ds)=k(s)\cosh(s/2)ds$, and for a symmetric positive measure $\nu$ define

$$
\mathcal E_\nu(p)=\tfrac12\int_{\mathbb R}ds\int \nu(dl)\,k(s)k(s+l)
                |p(s+l)-p(s)|^2.
$$

For compact smooth $f=kp$, subtract the zero pairing of $W*k$ with $k|p|^2$ from $Q(f,f)$. Symmetrizing in the two endpoints cancels the diagonal and gives $\mathcal E_j(p)-\mathcal E_{P_0dl}(p)$. This computation can first exclude $|l|<\eta$ in the off-diagonal difference and then let $\eta\downarrow0$. Since $M(1/2)=\xi(1)=1/2$, $(P_0*k)(s)=\cosh(s/2)$. When the two pole moments of $f$ vanish, the mixed term from $P_0$ is zero. Therefore

$$
Q(f,f)=\mathcal E_j(p)-\|p\|_{L^2(\pi_k)}^2,\qquad
p\perp 1,\ \tanh(s/2)\quad\text{in }L^2(\pi_k). \tag{9}
$$

The two orthogonality conditions are exactly the pole conditions, since $e^{\pm s/2}/\cosh(s/2)=1\pm\tanh(s/2)$. A compact smooth $f$ satisfying these conditions belongs to $D_0 C_c^\infty$: its convolution with the fundamental solution $e^{-|s|/2}$ vanishes beyond its support interval at both ends.

Let $J$ be the self-adjoint operator of the closed positive form obtained from $\mathcal E_j$ on compact smooth $p$ in this codimension-two space. The core is dense in the Hilbert norm by smooth compact approximation and subtraction of two fixed compact moment correctors. The difference map is closable into the $L^2$ space of the measure $\tfrac12 k(s)k(s+l)ds\,j(dl)$. Indeed almost-everywhere convergence of a subsequence in $s$ also holds at both endpoints for almost every $(s,l)$ by Fubini. The representation theorem for closed positive forms now applies.

**Threshold theorem.** There exists $c_*>0$ such that

$$
\mathcal E_j(p)\ge c_*\|p\|_{L^2(\pi_k)}^2,\qquad
\inf\sigma_{\rm ess}(J)=1. \tag{10}
$$

The eigenvalue $1$ has infinite multiplicity in each parity. Any spectrum of $J$ below $1$ consists of isolated eigenvalues of finite multiplicity, with $1$ their only possible accumulation point. The global Weil inequality requires $c_*=1$ as an admissible lower bound.

**Exterior estimate.** Fix $L>0$. For $s>L$, the contribution of prime edges joining $s$ to $[-L,L]$ has total rate, relative to the density of $\pi_k$ at $s$,

$$
r_L(s)=\frac{1}{\cosh(s/2)}
\sum_{|s-\log n|\le L}\frac{\Lambda(n)}{\sqrt n}k(s-\log n)
\longrightarrow 2\int_{-L}^L e^{-t/2}k(t)dt . \tag{11}
$$

Put $x=e^s$. The prime number theorem in the elementary form $\sum_{n\le x}\Lambda(n)\sim x$ gives convergence of $x^{-1}\sum_n\Lambda(n)\delta_{n/x}$ to Lebesgue measure on $[e^{-L},e^L]$ against this piecewise continuous weight. Substitute $t=-\log(n/x)$. Reflection gives the same limit at the other end. This is the only prime asymptotic used here. The limit in (11) increases to $2M(-1/2)=1$. [Selberg, *An elementary proof of the prime-number theorem*](https://www.math.lsu.edu/~mahlburg/teaching/handouts/2014-7230/Selberg-ElemPNT1949.pdf)

Given $\epsilon>0$, choose $L$ and then $R>L$ so that the rate is at least $1-\epsilon$ on both exterior tails. Keep only edges joining $|s|>R$ to $|t|\le L$. The two orientations cancel the factor $1/2$. In particular every form-domain $p$ vanishing on $[-R,R]$ satisfies $\mathcal E_j(p)\ge(1-\epsilon)\|p\|^2$. For a general $p$ use $|p(s)-p(t)|^2\ge(1-\alpha)|p(s)|^2-\alpha^{-1}|p(t)|^2$, $0<\alpha<1$. The total rate in the reverse direction is bounded uniformly on $|t|\le L$, since $\sum_n\Lambda(n)n^{-1/2} k(t\pm\log n)$ converges there uniformly. This gives

$$
\mathcal E_j(p)\ge(1-\alpha)(1-\epsilon)\|\mathbf1_{|s|>R}p\|^2
 -C_{L,\alpha}\|\mathbf1_{|s|\le L}p\|^2. \tag{12}
$$

**Local compactness.** On any fixed bounded interval the gamma part of $j$ controls the local difference integral with density $dl/|l|$ for $0<|l|<1$. Both theta factors are bounded below on a slightly larger interval. For any smooth compact cutoff $\chi$, multiplying by $\chi$ costs at most an additional $C_\chi\|p\|^2$ in that integral, because $|\chi(s+l)-\chi(s)|\le C_\chi |l|$. By Plancherel the multiplier of the resulting whole-line difference integral is a positive constant times $\int_0^1(1-\cos(\xi l))dl/l$, which grows as $\log|\xi|+O(1)$. Bounded form norm thus gives uniformly small high-frequency $L^2$ tails for $\chi p$. Together with compact support this gives precompactness in $L^2$ on the interval.

Now any weakly null sequence of Hilbert unit vectors of bounded form norm has local mass tending to zero. Applying (12), then sending $\alpha,\epsilon$ to zero, shows that its lower limiting energy is at least one. An infinite orthonormal sequence in a spectral subspace bounded strictly below one would contradict this estimate. Moreover the zero-energy vectors of $\mathcal E_j$ are constants because the gamma density is strictly positive at every nonzero lag. Orthogonality to $1$ excludes any nonzero such vector. This proves a strictly positive lower bound in (10).

**Exact vectors at the threshold.** For $|h|<(\log 2)/2$ let $f_h(s)=(D_0k)(s-h)$ and $p_h=f_h/k$. Both pole moments vanish. The real theta asymptotic $k(s)\asymp e^{(9/2)|s|}e^{-\pi e^{2|s|}}$ at infinity and the corresponding polynomial factors for its derivatives show $p_h\in L^2(\pi_k)$ because $2e^{-2|h|}>1$. To put it in the form domain use $f_{h,N}=D_0(\chi_N k(\cdot-h))$. The quotients converge in $L^2(\pi_k)$ by that strict inequality. The numerators are Cauchy in every fixed exponentially weighted $H^1$ norm. Continuity of the whole-line Weil pairing on these two-sided weighted tests follows from (1) by the correlation estimates of section 1, or by Cauchy–Schwarz with weights $e^{B|s|}$ and $e^{B|s+l|}$. Equation (9) applied to differences now gives form-norm convergence. Since $W*f_h=0$, the polarized (9) gives

$$
\mathcal E_j(p_h,p)=\langle p_h,p\rangle_{L^2(\pi_k)}
$$

first on the core and then on the form domain. Thus $Jp_h=p_h$. Distinct shifts are linearly independent: Fourier transformation of a relation among the numerators would annihilate a trigonometric polynomial on an interval where $\widehat{D_0k}$ is nonzero. Reflection gives independent even sums and odd differences for any sequence of distinct positive shifts in the allowed interval. The eigenvalue at one is consequently essential, as asserted.

Equations (9)–(12) reduce the residual sign on the prime side to the exclusion of isolated eigenvalues of this explicitly defined $J$ in $(0,1)$. They also explain why seeking any strict margin above $1$ would introduce a false requirement. The measure $\pi_k$ depends on position, and $J$ is an auxiliary operator for the inequality. The nonnegative global Weil form needed for a unitary dilation group still requires the sharp lower bound.
