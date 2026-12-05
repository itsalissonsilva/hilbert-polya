# Log 61. Signed matching across the exterior collar

## Verdict

The interior equation cancels the **entire constant term** in the exterior residual. It leaves a boundary coefficient that can multiply $\sqrt{\log(1/s)}$ at distance $s$ outside the interval. The first correction distinguishes a prime power with $\log n=2R$ and has opposite signs in the two parities. I could not prove $o(\varepsilon^d)$ for a hypothetical null vector, or exclude a first endpoint without RH.

On the particular generator of a $d$-dimensional endpoint null space, the upper bound obtained here is $O(\varepsilon^{d-1/2}\sqrt{\log(1/\varepsilon)})$. If the boundary coefficient vanishes, it improves to $O(\varepsilon^{d-1/2}/\sqrt{\log(1/\varepsilon)})$. Both allow the lower bound $c_R\varepsilon^d$ from Log 60. All estimates below are for the actual prime-side distribution. They are analytic arguments on paper. [Log 60, exterior lower bound and null-space structure](60_equality_in_the_exterior_theta_energy.md)

There is prior work on the leading logarithm. A 2026 preprint by bramble_trace gives the leading exterior profile with remainder $o(\sqrt{\log(1/s)})$ for localized Weil eigenfunctions. The derivation below uses an averaged interior equation to compute the finite part and the next signed term, keeping the prime activation explicit. It does not require the pointwise trace theorem in that preprint. [Boundary traces and support variation, equations (4.6)–(4.8)](https://rstation.ai/problems/riemann_hypothesis/papers/67)

## 1. What the interior equation allows at the edge

Let $f$ be a zero-extended eigenfunction of the localized Weil operator $A_R$ on $I=(-R,R)$, with eigenvalue $\lambda$ and parity $\eta=\pm1$. Set $S=W*f$ so that $S=\lambda f$ on $I$. The main case is $\lambda=0$. Fix $0<r<\min(1,R/2)$, put $u(s)=f(R-s)$, and write $L_s=\log(r/s)$. We split $S=L_r f+D_r f$, where

$$
L_r f(x)=\frac12\int_{|h|<r}\frac{f(x)-f(x+h)}{|h|}\,dh
$$

is understood weakly. Put $J(h)=e^{-|h|/2}/(1-e^{-2|h|})$ and $J_r(h)=J(h)-\mathbf1_{|h|<r}/(2|h|)$. The remainder is

$$
\begin{aligned}
D_r f(x)={}&\beta_r f(x)-\int J_r(h)f(x+h)\,dh
+\int 2\cosh((x-y)/2)f(y)\,dy\\
&-\sum_{n\ge2}\frac{\Lambda(n)}{\sqrt n}
\bigl(f(x+\log n)+f(x-\log n)\bigr),\\
\beta_r={}&-\gamma_E-\log(2\pi r).
\end{aligned} \tag{1}
$$

The sum is locally finite. To check the diagonal constant, subtract the multiplier $\int_0^r(1-\cos(th))\,dh/h$ from the gamma multiplier $\Re\psi(1/4+it/2)-\log\pi$ at large $|t|$. Their difference tends to $\beta_r$, and $J_r\in L^1$. [Suzuki, equation (1.2)](https://arxiv.org/html/2611.33001v1#S1)

Three regularity facts used below hold for rough eigenfunctions:

1. **Boundedness.** On $I$, the bounded perturbation $D_r$ is dominated in absolute value by convolution with a finite positive measure $\nu_R$, by restricting the pole kernel and the prime translations to the support differences. The Dirichlet semigroup of $L_r$ is dominated by its full-line positive convolution semigroup $p_t$. This follows first with $\delta<|h|<r$ by the positive convolution series with killing outside $I$, then by monotone convergence of the Dirichlet forms. The full-line multiplier of $p_t$ is $O_{r,t}((1+|\xi|)^{-t})$, so $p_t\in L^2$ for $t>1/2$. Iterating the bounded-perturbation formula for the semigroup gives the pointwise majorant $p_t*(\sum_{k\ge0}t^k\nu_R^{*k}/k!)*|f|$ on $I$. It maps $L^2$ to $L^\infty$. Apply it to $e^{-tA_R}f=e^{-t\lambda}f$.
2. **Continuous zero extension and edge decay.** In dimension one the Dirichlet logarithmic Laplacian with symbol $2\log|\xi|$ differs from $2L_r$ on $I$ by an $L^\infty$-bounded remainder for bounded supported inputs, as follows from its integral formula. The two Dirichlet form domains agree. Hence $f$ is a bounded weak solution of the logarithmic Laplacian equation with bounded right-hand side. The interval has an exterior sphere at each end. The boundary theorem gives continuity of the zero extension and $|u(s)|\le C/\sqrt{L_s}$ for small $s$. [Hernández-Santamaría, López Ríos and Saldaña, equation (1.2) and Theorem 1.1](https://arxiv.org/pdf/2401.18033#page=2)
3. **Modulus at interior prime images.** On a compact subinterval of $I$, $|f(x+h)-f(x)|=O(1/\log(1/|h|))$. For a smooth interior cutoff $\chi$, $(1+P)(\chi f)$ is bounded on the line, where $P=\tfrac12\log(1-\partial^2)$ has jump density $e^{-|h|}/(2|h|)$. The difference from $L_r$ is bounded, and the commutator with $\chi$ removes the $1/|h|$ singularity. The resolvent kernel of $1+P$ is a mixture, with weight $e^{-t}dt$, of heat kernels with heat time distributed as $\operatorname{Gamma}(t/2,1)$, by Fourier transformation. For a translation of size $h>0$, split heat times at $h$. The small-time part has mass at most $h^{t/2}/\Gamma(1+t/2)$ and the remaining heat kernels have $L^1$ translation difference $O(\sqrt h)$. Integration in $t$ gives an $L^1$ translation difference $O(1/\log(1/h))$ for the resolvent kernel, proving the asserted interior modulus.

## 2. The interior strip fixes the signed finite part

Let $m(s)=s^{-1}\int_0^s u(y)\,dy$, $J_0(s)=\int_s^r u(y)\,dy/y$, and $H_0=-D_r f(R)$. If $M(f)=\int e^{-y/2}f(y)\,dy=1$, (1) gives

$$
H_0=\int J_r(h)f(R+h)\,dh+
\sum_{n\ge2}\frac{\Lambda(n)}{\sqrt n}f(R-\log n)
-(e^{R/2}+\eta e^{-R/2}).
$$

The possible summand at $\log n=2R$ has value zero at the edge. Write $\overline H_s$ for the mean of $\lambda f-D_r f$ on $(R-s,R)$. Testing the interior equation against the normalized indicator of this strip cancels interactions with both endpoints inside the strip. The indicator belongs to the logarithmic form domain. The resulting equality for $s<r$ is

$$
\overline H_s
=\frac1{2s}\int_0^s u(t)
    \left[\log\frac rt+\log\frac r{s-t}\right]dt
-\frac1{2s}\int_0^s\int_s^{r+t}\frac{u(y)}{y-t}\,dy\,dt. \tag{2}
$$

Initially (2) gives $\overline H_s=L_s m(s)-J_0(s)/2+o(1)$. Indeed the two extra logarithms in the first integral have bounded mean after rescaling. For the second, the weight on $s<y<r$ differs from $1/y$ by $s^{-1}\log(y/(y-s))-1/y$, a positive weight of bounded integral concentrating at zero. The range $r<y<r+s$ contributes $O(s)$. Continuity and $u(0)=0$ give the errors claimed.

Put $V(L)=\int_0^L m(re^{-v})\,dv$. Integration by parts gives $J_0(s)=m(r)-m(s)+V(L_s)$. Consequently

$$
b(L)=LV'(L)-V(L)/2\ \longrightarrow\ b_\infty=H_0+m(r)/2.
$$

Since $(V/\sqrt L)'=b(L)L^{-3/2}$, there is a coefficient $A$ such that $V(L)=2A\sqrt L-2b_\infty+o(1)$ and $m(s)=A/\sqrt{L_s}+o(1/L_s)$. In particular,

$$
J_0(s)=2A\sqrt{L_s}-2H_0+o(1). \tag{3}
$$

We need one more term to separate a prime shift landing exactly on the opposite edge. On every fixed bounded $z$-interval, $\sqrt{L_s}\,u(sz)$ converges weakly against $L^1$ weights to $A$. This follows from its uniform bound and $\sqrt{L_s}\int_0^b u(sz)\,dz=b\sqrt{L_s}m(sb)\to bA$ for every $b>0$. For the weights below with $O(z^{-2})$ tails this convergence still applies: the boundary bound is uniform up to $z=s^{-1/2}$, and the remaining integral is $O(\sqrt{sL_s})$.

After rescaling in (2), the first integral minus $L_s m(s)$ contributes $A/\sqrt{L_s}+o(L_s^{-1/2})$, since the mean of $[-\log z-\log(1-z)]/2$ on $(0,1)$ is one. The second integral beyond $J_0(s)/2$ contributes $A/(2\sqrt{L_s})+o(L_s^{-1/2})$ before subtraction, using $\int_1^\infty[\log(z/(z-1))-1/z]\,dz=1$. From (1) the other side is $\overline H_s=H_0+(\lambda-\beta_r)A/\sqrt{L_s}+o(L_s^{-1/2})$. The nonthreshold prime images are interior or identically zero near the edge. The interior modulus handles them, and $J_r$ is of bounded variation, giving an $O(s)$ regular-convolution error. A threshold prime samples outside on this interior strip.

Thus $b(L)=b_\infty+b_1/\sqrt L+o(L^{-1/2})$, with $b_1=(\lambda-\beta_r-1)A$. Integrating the same differential identity gives $V(L)=2A\sqrt L-2b_\infty-b_1/\sqrt L+o(L^{-1/2})$. Substitution now yields

$$
J_0(s)=2A\sqrt{L_s}-2H_0-
          \frac{(\lambda-\beta_r)A}{\sqrt{L_s}}+o(L_s^{-1/2}). \tag{4}
$$

## 3. The outside equation and the prime at the threshold

Outside the interval $L_r f(R+s)=-\tfrac12\int_0^{r-s}u(y)/(s+y)\,dy$. The difference of this integral **before its factor** from $J_0(s)$ is $o(L_s^{-1/2})$: its rescaled weight $(1+z)^{-1}-\mathbf1_{z>1}/z$ has integral zero. The omitted upper slice costs $O(s)$. Write $q_R=\Lambda(n)/\sqrt n$ if $n=e^{2R}$ is an integer and $q_R=0$ otherwise. Formula (1) gives $D_r f(R+s)=D_r f(R)-\eta q_R u(s)+o(L_s^{-1/2})$. The active translate samples $f(-R+s)=\eta u(s)$ on this side. Combining with (4) proves

$$
\boxed{\displaystyle
S(R+s)=-A\sqrt{L_s}
+\frac{(\lambda-\beta_r)A}{2\sqrt{L_s}}
-\eta q_R u(s)+o(L_s^{-1/2}).} \tag{5}
$$

In particular $D_r f(R)+H_0=0$ cancels the full finite arithmetic part. The pole, gamma, and prime terms must be kept with their signs to obtain (5). If $A\ne0$, the right collar norm is asymptotic to $|A|\sqrt{\varepsilon L_\varepsilon}$. If $A=0$, it is $O(\sqrt{\varepsilon/L_\varepsilon})$, or $o(\sqrt{\varepsilon/L_\varepsilon})$ if $q_R=0$. At an activation the surviving term has opposite signs for even and odd tests.

## 4. How close this comes for a null vector

At a hypothetical first endpoint let $d=\dim\ker A_R$. Log 60 gives a nonzero compactly supported generator $f_0$ such that $g=f_0^{(d-1)}$ and all intermediate derivatives belong to this kernel. Apply (5) with $\lambda=0$ to $g$, and denote its coefficient by $A_g$. Across the edge, $S_0=W*f_0$ and its first $d-1$ distributional derivatives are locally $L^2$ and vanish on the interior. Consequently $S_0$ outside is the $(d-1)$-fold integral from the edge of $W*g$, with zero integration constants. For $d=1$ there is no integration. [Log 60, §§2–3](60_equality_in_the_exterior_theta_energy.md)

Writing $k=d-1$ gives

$$
S_0(R+s)=-\frac{A_g}{k!}s^k\sqrt{L_s}
           +O(s^k/\sqrt{L_s}).
$$

Indeed integrating a slowly varying square root of a logarithm contributes $s^k\sqrt{L_s}/k!+O(s^k/\sqrt{L_s})$, by scaling the integral to $(0,1)$. Thus for $A_g\ne0$ the one-sided collar norm is asymptotic to

$$
\frac{|A_g|}{k!\sqrt{2k+1}}\,
       \varepsilon^{d-1/2}\sqrt{L_\varepsilon}.
$$

For $A_g=0$ this norm is $O(\varepsilon^{d-1/2}/\sqrt{L_\varepsilon})$, with little-$o$ at that scale away from a prime-power activation. Since both functions have fixed parity, a bound on either edge controls the two-sided collar. For every $d$, proving **$\|W*g\|_{L^2(R,R+\varepsilon)}=o(\varepsilon)$** for this highest derivative would suffice: integration gives the extra $\varepsilon^{d-1}$ for the generator, contradicting Log 60. Equation (5) gives neither the required vanishing of $A_g$ nor this extra half-power.

One sign does follow from the null-space classification. Choose the top derivative $g$ real, let $\eta$ be its parity, and normalize $M(g)=1$. This choice is possible because time-domain conjugation preserves the null space. In Fourier variables it sends $B$ to a polynomial multiple of $B$; applying the involution twice makes that polynomial a constant phase. The transform of $g$ is a nonzero constant times $z^{d-1}B(z)$, which has no zero at $iy$ for $y>0$. Its real value $M_y(g)=\int e^{-yx}g(x)\,dx$ is therefore positive for every $y>0$. Integrating by parts using $\int_0^s g(R-t)\,dt=s\,m(s)$ gives

$$
\lim_{y\to\infty}y\sqrt{\log(ry)}\,e^{-Ry}M_y(g)=\eta A_g\ge0 .
$$

Indeed the left edge contributes $\eta$ times the Laplace integral of $g(R-s)$, and the asymptotic for $m(s)$ after (3) gives this limit by scaling $s$ by $1/y$. Thus if $A_g$ is nonzero, the normalized signed residual is eventually negative at the left edge and has sign $-\eta$ at the right. The limit can be zero despite strict positivity of every $M_y(g)$.

There is a check on the attempted inference from the interior equation. Choose a sufficiently short interval where Suzuki's local form is coercive and no prime jump acts between points in the interval or its immediate collar. The full off-diagonal density there is $b(h)=2\cosh(h/2)-J(h)$ for $h>0$. It is strictly increasing and negative for small $h$. On the positive half-interval the folded kernels $b(|x-y|)+\eta b(x+y)$ are strictly negative off the diagonal in both parities. A lowest eigenfunction in each parity can therefore be taken nonnegative on $(0,R)$: replacing its half-interval values by their moduli lowers the off-diagonal energy. The diagonal terms are preserved, and the reflected singularity $1/(x+y)$ gives a bounded $L^2$ pairing by the Carleman bound. These eigenfunctions have nonzero pole moment. For $x=R+s$ the same folded kernel is strictly negative against a nonzero nonnegative piece supported away from $0$ and $R$, and is nonpositive elsewhere. Hence $S(R+s)\le-c<0$ for all sufficiently small $s$. Equation (5) forces $A>0$ with this orientation. [Suzuki, small-interval coercivity and form definition](https://arxiv.org/html/2611.33001v1#S1)

These examples have positive eigenvalue. They verify on the actual operator in each parity that the signed boundary matching and the cancellation of $H_0$ can coexist with a nonzero obstructing coefficient. Whether the **zero** eigenvalue and the active prime shifts at a hypothetical first endpoint force further cancellation remains open.
