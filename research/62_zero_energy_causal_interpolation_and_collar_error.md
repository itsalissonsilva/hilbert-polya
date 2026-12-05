# Log 62. The zero eigenvalue, causal interpolation, and the collar error

## Verdict

At a hypothetical first endpoint, zero energy produces an **odd positive-real function** from the local prime-side Weil form. Its difference from the actual logarithmic derivative of $\xi$ is exactly the Laplace transform of the exterior residual divided by the transform of the top derivative. If the boundary coefficient is nonzero, the difference has a universal signed leading term on the positive real axis. A second identity extracts the square of the coefficient as a signed Weil energy.

Neither identity proves that the coefficient vanishes. A counterexample to one attempted inference is given below in each parity. It has a genuine zero eigenvalue, the same two-sided theta annihilation identity, and a nonzero boundary coefficient. The counterexample changes a smooth part of the arithmetic distribution. The outstanding estimate for the **unmodified** Euler and gamma terms is stated in §3. No zero-exclusion theorem is used.

## 1. The causal identity and a positive factorization

Write $I=(-R,R)$ and $W=C+\check C$, where $C$ is the distribution supported on $[0,\infty)$ in Log 51 (including half the diagonal term). Its Laplace transform in the Euler-product region is

$$
m(s)=\frac{X'(s)}{X(s)},\qquad X(s)=\xi(1/2+s),\qquad \Re s>1/2 .
$$

This normalization uses the gamma integral and the actual coefficients $\Lambda(n)/\sqrt n$ at $\log n$. It also gives $W*k=0$ for the arithmetic theta kernel $k$. [Log 51, equations (1)–(2)](51_prime_side_theta_schur_complement.md)

Suppose $A_R\ge0$ has a kernel of dimension $d>0$ at the first endpoint. Let $g=f_0^{(d-1)}$ be the real top derivative from Log 60, of parity $\eta$, normalized by $G(1/2)=1$, where $G(s)=\int_I e^{-sx}g(x)\,dx$. Its transform has no zeros in $\Re s>0$. Set $S=W*g$, $c=(C*g)|_I$, and

$$
P(s)=\int_I e^{-sx}c(x)\,dx,\qquad
L(s)=P(s)/G(s),\qquad
T(s)=\int_R^\infty e^{-sx}S(x)\,dx\quad(\Re s>1/2).
$$

Here $c\in L^2(I)$. Indeed $2c=((C-\check C)*g)|_I$ by the null equation. On these support differences the odd singular part is a truncated principal-value $1/h$ kernel, bounded on $L^2$ by its bounded Fourier multiplier. The remainder consists of integrable kernels and finitely many shifts. More generally the localized causal distribution acting on $g$ has no boundary delta: its logarithmically growing Fourier multiplier near the diagonal maps $L^2$ to $H^{-\alpha}$ for $0<\alpha<1/2$, which excludes point masses. [Log 60, exterior equation](60_equality_in_the_exterior_theta_energy.md)

The zero equation says $c(x)+\eta c(-x)=0$ in $I$. Thus $L$ is odd as a meromorphic function. For a general eigenvalue the same computation gives $L(s)+L(-s)=\lambda$ wherever defined. Causality gives a second exact identity: $C*g$ is zero to the left of $-R$ and equals $S$ to the right of $R$. Therefore

$$
T(s)=m(s)G(s)-P(s),\qquad \Re s>1/2. \tag{1}
$$

There is a sign for the full interpolation kernel. For $\Re s>0$ put

$$
h_s(x)=\int_{-R}^x e^{s(x-v)}g(v)\,dv,\qquad
p_s(x)=\int_{-R}^x e^{s(x-v)}c(v)\,dv,\quad x\in I .
$$

Extend $h_s$ by zero. It is $H^1$ on $I$, and the possible jump at $R$ is allowed in the logarithmic form domain. On $I$, $C*h_s=p_s$ by causal convolution. Both primitives vanish at $-R$ and their right traces are $e^{sR}G(s)$ and $e^{sR}P(s)$. Integrate the derivative of $p_s\overline{h_t}+h_s\overline{p_t}$. The terms containing $g,c$ have integral $Q_R(g,h_t)+Q_R(h_s,g)=0$. The remaining integral is $(s+\bar t)Q_R(h_s,h_t)$. Here $Q_R(u,v)=\langle C*u,v\rangle+\langle u,C*v\rangle$ on the interval, with inner product linear in the first argument. This decomposition extends to the displayed tests by the logarithmic form norm for the symmetric part and the bounded odd singular integral for the antisymmetric part. We obtain

$$
\boxed{\displaystyle
\frac{L(s)+\overline{L(t)}}{s+\bar t}
 =Q_R\left(\frac{h_s}{e^{sR}G(s)},\frac{h_t}{e^{tR}G(t)}\right).} \tag{2}
$$

Thus $\Re L(s)\ge0$ on the right half-plane and every finite matrix of the left side is positive semidefinite. This proof keeps arbitrary mixed coefficients. At a lowest eigenvalue $\lambda$ the same argument applied to $W-\lambda\delta_0$ gives the centered quotient $L-\lambda/2$. At zero there is no centering constant between (1) and the true arithmetic transform.

At a finite first endpoint $L$ cannot agree identically with $m$ in the Euler half-plane. Otherwise (1) and Laplace uniqueness give $S=0$ on the right exterior. Parity gives the same on the left, the interior is already zero, and Log 60 excludes endpoint atoms. Every small translate of the compactly supported $g$ would then belong to the kernel on a slightly larger interval. Distinct translates are linearly independent by Fourier transformation, contradicting compact resolvent there. This proves existence of a discrepancy without estimating its size.

## 2. What a nonzero boundary coefficient would contribute

Write $A$ for the right boundary coefficient of $g$ from Log 61. For real $y\to+\infty$ the two endpoint estimates there give

$$
y\sqrt{\log y}\,e^{-Ry}G(y)\longrightarrow\eta A,\qquad
\frac{y\,e^{Ry}}{\sqrt{\log y}}T(y)\longrightarrow -A .
$$

The first follows by integrating the interior edge average against the exponential kernel. The second follows by putting $v=y(x-R)$ into the right-tail transform and using $S(R+t)=-A\sqrt{\log(r/t)}+O(1/\sqrt{\log(r/t)})$ with fixed $r$. The part away from the collar is exponentially smaller; the prime sum gives at most $O_R((1+x)e^{x/2})$ growth at infinity for bounded compactly supported $g$. [Log 61, §§3–4](61_signed_matching_across_the_exterior_collar.md)

If $A\ne0$, (1) consequently gives

$$
\boxed{\displaystyle
\lim_{y\to\infty}\frac{e^{2Ry}}{\log y}\,[m(y)-L(y)]=-\eta .} \tag{3}
$$

Thus even an exponentially accurate approximation can retain the full nonzero boundary coefficient. An $o(e^{-2Ry}\log y)$ bound for this particular difference would force $A=0$. Merely bounding the Euler tail beyond $e^{2R}$ cannot give that conclusion. Its first nonzero prime power has logarithm strictly larger than $2R$, so that tail already decays faster on this ray. The separate exterior pole and prime sources are bounded near $R$ and each contributes $O_R(e^{-Ry}/y)$ to $T(y)$. Under $A\ne0$, dividing by $G(y)$ makes both $O_R(e^{-2Ry}\sqrt{\log y})$. The leading term in (3) comes from the singular gamma interaction with the arithmetic eigenfunction at the edge. The primes can affect it through the interior equation determining $g$.

There is a real-variable signed test for the same coefficient. For $y>1$ set $v_y(x)=\int_x^\infty e^{-y(t-x)}g(t)\,dt$. Its autocorrelation inserts the convolution kernel $e^{-y|x|}/(2y)$ in the mixed pairing with $g$. Therefore

$$
Q(v_y,v_y)=
\left\langle W*g,\frac{e^{-y|\cdot|}}{2y}*g\right\rangle
=\frac{\eta}{y}G(y)T(y),\qquad
\lim_{y\to\infty}y^3Q(v_y,v_y)=-A^2. \tag{4}
$$

The interior integral vanishes exactly at zero energy. On $x>R$ the second factor is $\eta G(y)e^{-yx}/(2y)$, and parity gives an equal contribution on the left. Exponential decay of the test and the bound above on the exterior source justify the pairings, or one can take compact cutoffs first. The test $v_y$ extends past the left endpoint. Local positivity on $I$ cannot be applied to (4). A nonnegative lower limit for these particular signed energies would settle the coefficient question.

## 3. The remaining estimate for the collar norm

Controlling the coefficient alone does not deliver the half-power required in Log 61. By Plancherel applied to $e^{-yu}S(R+u)\mathbf1_{u>0}$, the exact remaining estimate is

$$
\begin{aligned}
&\|S\|_{L^2(R,R+\varepsilon)}=o(\varepsilon)
\\[-2pt]
&\quad\Longleftrightarrow\quad
\int_{\mathbb R}|m(y+it)G(y+it)-P(y+it)|^2\,\frac{dt}{2\pi}
=o(e^{-2Ry}y^{-2}). \tag{5}
\end{aligned}
$$

Indeed $e^{2Ry}$ times the integral equals $\int_0^\infty e^{-2yu}|S(R+u)|^2du$. It dominates $e^{-2}\int_0^{1/y}|S(R+u)|^2du$. Conversely, integrate by parts using $\int_0^v|S(R+u)|^2du=o(v^2)$ near zero and the exponential growth bound away from zero. When $A\ne0$, the rescaled integral is asymptotic to $|A|^2\log y/(2y)$. The positive kernel in (2) bounds correlations of the local interpolant. The cancellation needed in (5) involves its difference from the independently fixed Euler and gamma data.

## 4. Can the theta annihilation and local positivity alone supply the sign?

The following test produces a genuine zero eigenvalue and $A\ne0$ in either prescribed parity for a **smoothly perturbed** distribution. It addresses the inference that zero energy, either parity, the prime atoms, and the exact global identity $W*k=0$ suffice to rule out the leading term. The examples do not satisfy the unmodified one-sided Euler identity in §1.

Take a real even nonzero $\psi=(-\partial^2+1/4)h$, with $h$ smooth and supported in a sufficiently short interval of known local coercivity. Define the smooth even $K_0=W*(\psi*\widetilde\psi)$. Both exponential moments of $\psi$ vanish, so the pole distribution contributes zero to $K_0$. Also $K_0*k=0$ by the exact theta identity and associativity, justified by the compact smooth factor and double-exponential decay of $k$. The same holds for derivatives of $K_0$. Direct differentiation gives $K_0(0)=Q(\psi,\psi)>0$, $K_0''(0)=-Q(\psi',\psi')$, and $K_0^{(4)}(0)=Q(\psi'',\psi'')$. [Suzuki, short-interval coercivity and prime-side formula](https://arxiv.org/html/2611.33001v1#S1)

Fix a second, sufficiently small radius $a$. On $(-a,a)$ consider $W_c=W-cK$, $c\ge0$. This retains all prime atoms, the explicit pole kernel and the diagonal singularity. After unitary rescaling to $(-1,1)$ the original form is bounded below by $(\ell-O(1))\|b\|_2^2$, $\ell=\log(1/a)$, and its value on a fixed unit test is $\ell+O_b(1)$ for the constant and linear tests below. Indeed the gamma symbol is $\log(2+|t|)+O(1)$. The negative part of $\log|t|$ on $|t|\le1$ has bounded integral against $|\widehat b|^2$, since $|\widehat b|\le\sqrt2\|b\|_2$. There are no active internal prime shifts on these short intervals.

* **Even crossing.** Take $K=K_0/K_0(0)$. Its rescaled convolution operator has kernel $a+O(a^3)$ uniformly, so the leading even eigenvalue is $2a$ and the odd restriction has norm $O(a^3)$. At $c=\ell/a$ the even constant test has negative energy. The odd form stays coercive throughout $0\le c\le\ell/a$.
* **Odd crossing.** Take a positive multiple of $-K_0''-[Q(\psi',\psi')/Q(\psi,\psi)]K_0$, normalized to $K(x)=-x^2+O(x^4)$. The second derivative is strictly negative at zero by strict Cauchy–Schwarz for $\psi,\psi''$ on their positive window; compact support excludes proportionality. The rescaled convolution operator is $a^3$ times the kernel $-(x-y)^2$, up to $O(a^5)$ in norm. That kernel has odd eigenvalue $4/3$ on the linear test. Its largest even eigenvalue is $2/\sqrt5-2/3<1$, by restricting to $\operatorname{span}\{1,x^2\}$. Hence at $c=\ell/a^3$ the odd test has negative energy and the even form stays coercive up to this value.

In each case continuity in $c$ gives a parameter with lowest eigenvalue exactly zero. At that parameter the designated parity has strictly negative folded off-diagonal density on the positive half-interval and just to its right. Indeed the original density $b(h)=2\cosh(h/2)-e^{-h/2}/(1-e^{-2h})$ is negative and increasing for small positive $h$. In even parity subtracting $c[K(|x-y|)+K(x+y)]$ preserves strict negativity because $K>0$ there. In odd parity subtracting $c[K(|x-y|)-K(x+y)]$ does so because $K$ is decreasing there. Taking the half-interval modulus lowers the energy of a sign-changing real minimizer strictly. This makes the ground space simple: two independent ground vectors would admit orthogonal minimizers of one sign, whose difference would change sign. Choose its generator $g\ge0$ on $(0,a)$. Its moment is nonzero. No shorter window can have a null vector, since its small translates would all be null in the finite-dimensional kernel on $(-a,a)$. Thus $a$ is a first endpoint, with $d=1$ and $g$ itself the top derivative.

For $x>a$ sufficiently close to $a$ the same strictly negative folded kernel gives $(W_c*g)(x)\le-c_g<0$ by integration on an interior set where $g$ has positive mass. Adding the smooth convolution term to (1) of Log 61 changes the continuous finite part on both sides equally. Its edge matching proof still gives $(W_c*g)(a+s)=-A\sqrt{\log(r/s)}+o(1)$. Consequently $A>0$ for this choice of sign of $g$. The modified form has a zero eigenvalue and a collar norm asymptotic to $|A|\sqrt{\varepsilon\log(1/\varepsilon)}$.

The models keep $W_c*k=0$ but their causal transform is $m(s)-c\int_0^\infty e^{-sx}K(x)\,dx$. The extra term cannot vanish throughout the Euler half-plane, by uniqueness of the Laplace transform. This is the distinction the test isolates: the two-sided theta identity and the positive local factorization allow a nonzero $A$ even at zero energy. For the original $W$, an estimate using its **exact one-sided arithmetic normalization** strong enough for (3) and (5) remains open.
