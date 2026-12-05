# An after-integration comparison for the real theta kernel

**Verdict.** The integrated arithmetic kernel has a positive Cauchy Gram matrix as its leading term on each tail. I proved a quadratic-form comparison for every fixed rank, **uniformly even as the probe locations coalesce**, sufficiently far out on the two tails. With any fixed minimum spacing on each tail the comparison is uniform in rank. There is also an unconditional all-rank positivity result on the *whole line* for sufficiently widely separated probes. All three results allow arbitrary complex coefficients. The rank and spacing restrictions have not both been removed on a fixed interval, so global Weil positivity and the dilation generator remain open.

## The integrated comparison

Use Log 45’s normalization $\widehat k(z)=\xi(1/2+iz)$. For any real probes $u_j$ and complex $c_j$ the exact starting identity is

$$
\sum_{i,j}c_i\bar c_j L(u_i,u_j)
=2\Re\int_0^\infty
\left(\sum_i c_i(s+u_i)k(s+u_i)\right)
\overline{\left(\sum_j c_j k(s+u_j)\right)}\,ds . \tag{1}
$$

Evenness of $k$ converts the kernel in (1) to $2\int_{|u+v|/2}^\infty t\,k(t+(u-v)/2)k(t-(u-v)/2)\,dt$. Thus (1) includes all mixed terms and both signs of the probes. [Exact mixed Weil pairing, Log 45](45_coupled_theta_form.md)

Put $A_r=\pi e^{2r}$ and $d(r)=k(r)\sqrt{r/(2A_r)}$ for $r>0$. For probes with $|u_i|\ge R>0$ set $r_i=|u_i|$ and introduce the matrices

$$
D_{ii}=d(r_i),\quad \Gamma_{ij}=\frac{L(u_i,u_j)}{d(r_i)d(r_j)},\qquad
S_{ij}=\mathbf1_{\{\operatorname{sgn}u_i=\operatorname{sgn}u_j\}}
              \operatorname{sech}(r_i-r_j).
$$

The first identity that supplies a sign at arbitrary order is

$$
\operatorname{sech}(r-t)=
\int_0^\infty \sqrt{2A_r}\,e^{-A_r y}
                   \sqrt{2A_t}\,e^{-A_t y}\,dy . \tag{2}
$$

Thus $S$ is a Gram matrix in two copies of $L^2(0,\infty)$, one per tail. The comparison with the *actual integrated form* is as follows.

* For each integer $n\ge1$ there is $\varepsilon_n(R)\to0$ such that $(1-\varepsilon_n(R))S\preceq\Gamma\preceq(1+\varepsilon_n(R))S$ for every configuration of at most $n$ probes in the two tails. No lower gap or upper diameter is required.
* For each $h>0$ the same inequality holds with $\varepsilon_h(R)\to0$ for **all** finite configurations whose locations on each individual tail have gaps at least $h$. In particular a reflected pair $r,-r$ is allowed. On these configurations $S$ has a lower bound $m_h I$ independent of their size.

When $\varepsilon<1$ this proves strict positivity for distinct probes. It also gives an exact square. With $E=S^{-1/2}(\Gamma-S)S^{-1/2}$, the energy is $\|(I+E)^{1/2}S^{1/2}Dc\|^2$. The independently proved bound $\|E\|\le\varepsilon$ justifies the convergent binomial series for the square root. Repeated probes can be merged.

### Arithmetic estimate after integrating the two theta factors

For large positive $r$ the leading Gaussian in the theta series gives

$$
k(r)=4\pi^2 e^{9r/2}e^{-A_r}\big(1+O(e^{-2r})\big).
$$

Indeed the $n=1$ term is $e^{r/2}(4A_r^2-6A_r)e^{-A_r}$ and the remaining terms have $n^2A_r\ge4A_r$. The estimate holds uniformly on closed complex substrips $|\Im r|\le\theta<\pi/4$ as $\Re r\to\infty$, with error $O_\theta(e^{-2\Re r})$. Theta inversion gives evenness there. In particular, throughout each such strip,
$|k(z)|\ll_\theta \exp(9\Re z/2-\pi\Re e^{2z})$. On the negative tail the estimate follows from the stronger decay at $-z$. [Theta identity and normalization, Log 41](41_single_seed_signed_prime_sum.md)

For $u,v\ge R$ substitute $y=e^{2s}-1$ in (1). After dividing by $k(u)k(v)$ the resulting integral is

$$
\tfrac12\int_0^\infty
[u+v+\log(1+y)](1+y)^{7/2}e^{-(A_u+A_v)y}
\big(1+O(e^{-2R})\big)\,dy .
$$

The estimate inside is uniform for all $y\ge0$. Integrating gives $(u+v)/(2(A_u+A_v))(1+O(e^{-2R}))$. For example, subtract the constant $u+v$ from the amplitude and integrate the resulting $O((1+u+v)y(1+y)^4)$ against the exponential. After normalization this reads

$$
\Gamma(u,v)=\frac{u+v}{2\sqrt{uv}}\operatorname{sech}(u-v)
            (1+O(e^{-2R})). \tag{3}
$$

It applies to the negative tail by reflection. The same estimate holds holomorphically in fixed sufficiently narrow complex neighborhoods of the positive $u,v$, using $\Re(A_u+A_v)\gg |A_u|+|A_v|$ there and the positive branch of the square root. On the real axis $(u+v)/(2\sqrt{uv})-1\le (u-v)^2/(8R^2)$. Thus the same-tail error is bounded by $C(R^{-2}+e^{-2R})(1+|u-v|^2)\operatorname{sech}(u-v)$.

The mixed tails need a separate estimate. For $u,v\ge R$, put $M=(u+v)/2$ and $p=u-v$. In $L(u,-v)$ change variables from $t\ge |p|/2$ to $y=\cosh(2t)-\cosh p$. The exact amplitude multiplying $k(M+t)k(M-t)$ is $\operatorname{arcosh}(\cosh p+y)/(2\sqrt{(\cosh p+y)^2-1})$. On the real line it is at most $|p|/(2\sinh|p|)$ with its continuous value at zero. The global theta bound gives

$$
\frac{|k(M+t)k(M-t)|}{k(u)k(v)}
\ll \exp(-2\pi e^{u+v} y).
$$

Integrating and restoring the normalization gives

$$
|\Gamma(u,-v)|\ll\frac{1}{\sqrt{uv}}\frac{|u-v|}{\sinh|u-v|}. \tag{4}
$$

For the collision argument below it is also necessary that the mixed kernel and its derivatives tend to zero. Here are details. Allow $u,v$ small complex displacements, with $|\Im u|,|\Im v|\le\theta<\pi/8$. Along the horizontal ray $\cosh p+y$, the branch of $2t=\operatorname{arcosh}(\cosh p+y)$ with nonnegative real part satisfies $|\Im(2t)|\le|\Im p|$. This follows from $\cosh(a+ib)=\cosh a\cos b+i\sinh a\sin b$. At fixed nonzero imaginary part, increasing the real part decreases $|b|$ in $|b|<\pi/2$. The real-axis case follows by continuity. Both the amplitude and the product of theta functions are even in $t$, hence regular at the branch point $t=0$. The amplitude is uniformly bounded and the exponential after division by $k(u)k(v)$ has modulus at most $C\exp(-2\pi\Re(e^{u+v})y)$. This continues the normalized mixed kernel with bound $C/\sqrt{\Re u\,\Re v}$. Cauchy estimates on smaller neighborhoods control every fixed mixed derivative.

### Uniformity for signed combinations

For $h$-separated probes on one ray, the Fourier density of $\operatorname{sech} t$ is $1/(2\cosh(\pi\xi/2))$ in the convention $K(t)=\int e^{it\xi}d\nu(\xi)$. To get a lower bound, integrate on $[-T,T]$ against $(1-|\xi|/T)_+$ with $T=8/h$. Its normalized Gram has diagonal one and entries $\operatorname{sinc}^2(T(u-v)/2)$. Each off-diagonal absolute row sum is at most $8\zeta(2)/(Th)^2<1/2$. Therefore $S\ge m_h I$, with $m_h=T/(4\cosh(\pi T/2))$. The row sums of the error in (3) are $O_h(R^{-2}+e^{-2R})$. Those of the mixed block in (4) are $O_h(R^{-1})$ since the moduli on the opposite ray are $h$-separated. The Schur bound proves the second comparison uniformly over all coefficients and all matrix sizes.

For the fixed-rank comparison, an entrywise estimate alone is insufficient when probes approach each other. Suppose relative convergence fails along configurations with $R\to\infty$ and at most $n$ distinct points. Pass to a subsequence of constant size and signs. On each tail group the sorted radii into clusters with bounded relative distances, taking a subsequence so the gaps between clusters tend to infinity and the offsets in each cluster converge. Within each group whose offsets converge to the same value, change basis from point evaluations to successive Newton divided differences. Make this same invertible congruence on $\Gamma$ and $S$.

On bounded offsets, (3) implies convergence of every fixed mixed derivative to that of $\operatorname{sech}(u-v)$ by the complex bounds and Cauchy's formula. Entries across divergent same-tail gaps tend to zero with their derivatives by (3), since the hyperbolic secant decays exponentially in the gap. The mixed signs have the derivative bounds following (4). The integral formula for divided differences, as averages of derivatives divided by factorials, therefore gives identical block-diagonal limits for the two transformed matrices. Each limit block is strictly positive because its quadratic form is the integral of the squared modulus of an exponential polynomial $\sum_{\alpha,j}c_{\alpha,j}(i\xi)^je^{i\alpha\xi}$ against the strictly positive Fourier density of $\operatorname{sech}$. Distinct frequencies and their successive derivatives are linearly independent. Consequently the transformed reference matrix stays bounded below along this subsequence and the relative error tends to zero. This contradicts the assumed failure. This proof covers arbitrarily near-coincident sites, including clusters on both rays.

There is also a global sparse corollary. There exists a fixed $H$ such that for every $H$-separated finite subset of the entire real line, $[L(u_i,u_j)/\sqrt{L(u_i,u_i)L(u_j,u_j)}]\ge I/2$. To see this, $L(r,r)\asymp k(r)^2(1+r)e^{-2r}$ for $r\ge0$ by (3), strict positivity and compactness. The preceding real integrals give bounds for the normalized entries at moduli $r,t\ge0$ of $C(1+d)e^{-d}$ on the same ray and $C(1+d)e^{-d}/\sqrt{(1+r)(1+t)}$ on opposite rays, $d=|r-t|$. These bounds extend to zero using the global theta bound and the positive lower bound on compact sets for the ratio of $k$ to its leading envelope. Same-ray off-diagonal row sums tend to zero as $H\to\infty$. On opposite rays $r+t\ge H$. At $d<H/2$ there are at most two sites and $\min(r,t)\ge H/4$. All other terms have an exponentially small row sum. Choosing $H$ sufficiently large proves the corollary.

## Testing the extension to unrestricted configurations

There is an exact obstruction to extracting even a small fixed multiple of the simplest integrated Cauchy term from $L$ on an open interval. Define

$$
C(u,v)=\frac{k(u)k(v)}{A_u+A_v}.
$$

On a bounded-width far-tail window, $R C(u,v)$ is precisely the local leading term from (3) before diagonal normalization. Nevertheless, on **every** open positive interval and for **every** $\alpha>0$ there is a finite signed combination on which $L-\alpha C$ is negative.

Here is the proof. In $L^2(0,\infty)^3$ consider the vector, as a function of $s\ge0$,
$$
V(u)=\big(k(u+s),\ (u+s)k(u+s),\ k(u)e^{-A_u s}\big).
$$
It is holomorphic for $|\Im u|<\pi/4$, by the theta estimates and $\Re A_u>0$. The bounded Hermitian form swapping the first two coordinates and using $-\alpha I$ on the third has Gram kernel $L-\alpha C$ on these vectors for real $u$. The closed linear span of $V(u)$ on any open interval contains every $V(u)$ for real $u$. Indeed, a continuous functional vanishing on that interval vanishes throughout the strip by the identity theorem. Positivity on all finite combinations in one interval would thus imply $L(-r,-r)\ge\alpha C(-r,-r)$ for every $r>0$. But by evenness and (3),
$$
L(-r,-r)\sim r k(r)^2/(2\pi e^{2r}),\qquad
C(-r,-r)= k(r)^2 e^{2r}/(2\pi).
$$
The ratio tends to zero. This disproves the proposed uniform lower comparison using the exact integrated kernel, independently of RH.

Retaining finitely many theta modes and **all** their mixed terms also does not supply a positive approximant for arbitrary configurations. Let
$k_N(u)=e^{u/2}\sum_{n\le N}(4y_n^2-6y_n)e^{-y_n}$, $y_n=\pi n^2e^{2u}$, and form $L_N$ by (1). On $u>0$ this uses the true theta sum with a cutoff. The entries converge to those of $L$ on each fixed finite configuration. For every sufficiently large $N$, however, $L_N$ has a negative finite quadratic form on every open positive interval. Indeed on $u=-\log N+v$, $-2\le v\le-1$, all summands are negative and those with $N/2\le n\le N$ give $|k_N(u)|\gg\sqrt N$. The positive-$u$ part of $\int_\mathbb R u k_N(u)^2du$ stays bounded since $0\le k_N\le k$ there. Its negative part has magnitude $\gg N\log N$. Consequently $L_N(a,a)=2\int_a^\infty t k_N(t)^2dt<0$ for some $a<0$. The same holomorphic closed-span argument with the first two coordinates of $V$ formed from $k_N$ puts a negative finite combination in the prescribed positive interval. The negative-$a$ calculation uses the analytic continuation of the finite sum. The witnessing probes all lie in the prescribed positive interval. Evenly reflecting the truncated formula outside the positive axis leaves the same witness, since (1) then samples only positive arguments. In the *full* theta identity, evenness instead gives $\int_\mathbb R t k(t)^2dt=0$ exactly.

For $L$ itself, the first two coordinates of $V$ show by the same argument that positivity for all finite combinations on any one fixed open interval would propagate to all real locations. The dense-span result of Log 45 would then yield Weil positivity. The comparison (2)–(4) proves a sign after integration with all coefficients retained, but at dense spacing its tail threshold depends on rank. The still-open inequality is nonnegativity of (1) uniformly over those unrestricted combinations. The finite-theta-mode test explains why passing entrywise to the modularly complete kernel cannot supply that sign by positivity of the approximants.
