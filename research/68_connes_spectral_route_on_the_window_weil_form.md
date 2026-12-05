# Log 68. Connes' spectral route on the window Weil form

**Finding.** Connes' 2026 route to RH does not pass through Weil positivity. It works with the lowest eigenvector of the Weil form restricted to a window, which is this repository's window form $Q_a$. Three statements are proved here on paper, and one is measured.

1. *Simplicity forces real zeros.* If the lowest eigenvalue of $Q_a$ is simple, every zero of the Fourier transform of its eigenfunction is real. The proof is Log 59's zero reflection pushed one step further. It uses neither positivity nor RH, and it does not need the eigenfunction to be even.
2. *The pole-free part is Perron–Frobenius.* Its off-diagonal kernel is everywhere non-positive. So it has a simple, strictly positive, even ground state. The pole term is a rank-one perturbation in each parity. This reduces Connes' first open problem (simple bottom, even eigenvector) to one non-orthogonality condition and one comparison of two roots.
3. *The index shadow.* Positivity on a window forces the pole-free part to have at most one negative eigenvalue; numerically it has exactly one. This is the analytic counterpart of the Hodge index theorem in signature form, with the Perron–Frobenius ground state in the role of the ample class.
4. *Measured.* High-precision computations from $a=\tfrac12\log2$ to $a=\tfrac12\log13$ find the bottom always simple and even. The gaps grow with $a$. The eigenfunction moves toward Riemann's $\Phi$, and the zeros of its transform match the zeta ordinates super-exponentially in $a$.

What remains is Connes' second open problem: showing that the eigenvector converges to $\Phi$ fast enough for Hurwitz' theorem. That is where the content of RH sits on this route. None of the numerics is interval-certified.

## Motivation

The operator in this repository comes from positivity. [`prime_dilation_of_positive`](../Lean/HilbertPolya/PrimeDilationFromWindows.lean#L44) builds the Stone generator from Weil positivity, and sparse prime windows supply that positivity. Logs 59–65 tried to reach window positivity from Suzuki's continuation, the exterior collar and the theta surplus. Each attempt reduced to a margin or collar estimate of the same strength as window positivity itself. [Log 63](63_audit_of_logs59_to_62_and_suzuki_sweep_obstructions.md)

The geometric programme of Connes and Consani was the natural place to look next. Log 66 identified their Frobenius-correspondence pairing with the repository's mixed Weil form. The pole term is the pair of rulings, and the primitive tests are those with both moments zero. Log 66 also located the missing step: an index inequality on the square. [Log 66, §§2 and 5](66_arakelov_intersections_and_the_weil_form.md)

The Riemann–Roch theorem they have proved lives on the arithmetic *curve*. For an Arakelov divisor $D$ on $\overline{\operatorname{Spec}\mathbb Z}$, it gives $\dim_{\mathbb S}H^0(D)-\dim_{\mathbb S}H^1(D)=\lceil\deg D/\log2\rceil'+1$. The dimensions are integers (minimal generating sets over the sphere spectrum), and there is no genus term. Nothing comparable exists yet on the square, so the geometric step cannot be tested in this repository. [Connes–Consani, Theorem 1.1](https://arxiv.org/abs/2306.00456)

Connes' 2026 letter puts the active effort on a different route, built on the same window form. Each step of that route can be stated and computed with the repository's tools, so it is the step that can be explored now. [Connes, §§6–7](https://arxiv.org/abs/2602.04022)

## 1. Connes' statements in this repository's normalization

Connes defines $QW_\lambda$ as the restriction of the Weil quadratic form to test functions supported in $[\lambda^{-1},\lambda]$. It is realized by a lower-bounded self-adjoint operator $A_\lambda$ with compact resolvent on $L^2([\lambda^{-1},\lambda],du/u)$. Under $x=\log u$ this is the window form $Q_a$ of Log 59 on $L^2(-a,a)$, with $a=\log\lambda$. The agreement of the first-zero accuracy at $\lambda=\sqrt{13}$ in §6 is consistent with this identification. The objects of the letter correspond as follows.

- $\theta_x$ is the lowest eigenvector, rescaled, with $x=\lambda^2$; here it is the lowest eigenfunction $k_a$ of $Q_a$.
- $k_\lambda=E(h_\lambda)$ is an explicit approximant. It applies the summation map $E(f)(u)=u^{1/2}\sum_{n\ge1}f(nu)$ to the combination $h_\lambda$ of the prolate functions $h_{0,\lambda},h_{4,\lambda}$ that has vanishing integral.
- In the limit, $h_\lambda$ becomes the Hermite combination $h_4-12h_0=32g$, with $g(y)=(2\pi^2y^4-3\pi y^2)e^{-\pi y^2}$ and $\int g=0$. Here $h_n(y)=H_n(\sqrt{2\pi}\,y)e^{-\pi y^2}$. So the limit object $E(g)(e^u)=e^{u/2}\sum_n g(ne^u)$ is Riemann's
$$
\Phi(u)=\sum_{n\ge1}\bigl(2\pi^2n^4e^{9u/2}-3\pi n^2e^{5u/2}\bigr)e^{-\pi n^2e^{2u}},\qquad
\Xi(t)=\int_{\mathbb R}\Phi(u)e^{itu}\,du .
$$
- Since $\widehat\Phi=\Xi$ vanishes at every ordinate, $\Phi$ is a global null vector, $W*\Phi=0$. It is a theta null vector of the kind used in [Log 51](51_prime_side_theta_schur_complement.md) and [Log 59, §2](59_suzuki_continuation_and_the_signed_surplus.md).

The letter contains three statements about these objects.

- A real-zero theorem, attributed to joint work with van Suijlekom. A lower-bounded self-adjoint operator whose minimal eigenvalue is simple and isolated, with even eigenfunction, yields an entire function with only real zeros.
- Fact 6.4. The transform of $k_\lambda$ converges to $\Xi$ uniformly on closed substrips of $|\Im z|<\tfrac12$, with error $c\lambda^{-1/2-\alpha}(1-2\alpha)^{-1}$ on $\Im z=\alpha$. It is justified there by classical prolate-to-Hermite–Weber estimates.
- Two open items (§6.6).
  - **(O1)** The smallest eigenvalue of $QW_\lambda$ is simple, with even eigenvector.
  - **(O2)** $k_\lambda$ is a sufficiently good approximation of $\theta_x$.

The abstract reports approximations to the first 50 zeros from primes below 13, with accuracies from $2.6\times10^{-55}$ to $10^{-3}$.

I read §§6.4–6.6 and the abstract verbatim. The statement of the real-zero theorem I read only through a summary, so I have not compared its proof with Proposition 1 below.

## 2. Simplicity forces real zeros

Let $Q_a$ be the closed local form of [Log 59, §1](59_suzuki_continuation_and_the_signed_surplus.md), with $Q_a(f,f)=W(f*\widetilde f)$. Its form domain is the functions in $L^2(-a,a)$ with $\int\log(2+|t|)|\widehat f(t)|^2dt<\infty$, and it has compact resolvent. Let $\lambda_1(a)$ be its lowest eigenvalue, and write $\widehat f(z)=\int f(x)e^{izx}dx$.

**Proposition 1.** If $\lambda_1(a)$ is simple with eigenfunction $k$, then every zero of $\widehat k$ is real.

*Proof.*
1. Suppose $\widehat k(\alpha)=0$ with $\Im\alpha\ne0$, and set $\widehat h(z)=\widehat k(z)\,(z-\bar\alpha)/(z-\alpha)$. The apparent pole is removable.
2. On $\mathbb R$ the factor has modulus one. So $|\widehat h|=|\widehat k|$ there, and $h$ has the same $L^2$ norm and the same logarithmic norm as $k$.
3. The factor tends to $1$ at infinity, so $\widehat h$ has the same exponential type as $\widehat k$ in each half-plane. By Paley–Wiener, $h$ is supported in $[-a,a]$.
4. The autocorrelations have transforms $|\widehat h|^2=|\widehat k|^2$ on $\mathbb R$, so $h*\widetilde h=k*\widetilde k$. Hence $Q_a(h,h)=Q_a(k,k)=\lambda_1\|h\|_2^2$, and $h$ minimizes the Rayleigh quotient.
5. So $h$ is an eigenfunction for $\lambda_1$. By simplicity $h=ck$, which would make the Möbius factor constant. This is a contradiction. $\square$

The argument is the reflection that Log 59 §1 uses to bound the exponential moment. There it moves zeros so as to raise $|\widehat f(i/2)|$. Here the same invariance turns a non-real zero into a second eigenfunction. No sign of $\lambda_1$ is used, so the proposition holds whether or not the window is positive.

Since $Q_a$ commutes with complex conjugation and with $x\mapsto-x$, a simple eigenfunction can be taken real, and it is even or odd. Evenness matters only for comparison with the even function $\Xi$.

## 3. The Hurwitz step

**Proposition 2.** Suppose $a_j\to\infty$, the bottom of each $Q_{a_j}$ is simple, and $\widehat k_{a_j}(0)\ne0$. Suppose also that $\widehat k_{a_j}/\widehat k_{a_j}(0)$ converges uniformly on compact subsets of $S=\{|\Im z|<\tfrac12\}$ to $\Xi\cdot P$, with $P$ holomorphic and zero-free on $S$. Then RH holds.

*Proof.* All nontrivial zeros lie in the open strip $S$. By Hurwitz' theorem each zero of $\Xi P$ in $S$ is a limit of zeros of the $\widehat k_{a_j}$, and these are real by Proposition 1. $\square$

The factor $P$ costs nothing in the proof, since Hurwitz' theorem sees only zeros. Section 6 shows that $\widehat k_a/\widehat k_a(0)$ differs from $\Xi/\Xi(0)$ by a slowly vanishing amount, while its zeros match the ordinates far more closely.

## 4. Perron–Frobenius and the pole as a rank-one perturbation

Write $C(h)=\int f(x)f(x+h)\,dx$ (zero extension), $J(h)=e^{-h/2}/(1-e^{-2h})$, $r=2a$ and $\beta_r=-\gamma_E-\log(2\pi r)$. Split
$$
Q_a=Q_a^\circ+\Pi,\qquad \Pi(f)=2M_-(f)M_+(f),\quad M_\mp(f)=\int e^{\mp x/2}f(x)\,dx .
$$
Regrouping the archimedean integrand of the window form gives
$$
Q_a^\circ(f)=V_a\,C(0)+\int_0^{2a}J(h)\int_{\mathbb R}|f(x+h)-f(x)|^2\,dx\,dh
-2\sum_{\log n<2a}\frac{\Lambda(n)}{\sqrt n}C(\log n),
$$
$$
V_a=\beta_r+\int_0^{2a}\Bigl(\frac1h-2J(h)\Bigr)dh .
$$
The integrand of $V_a$ is bounded near $h=0$. [Window form, Log 61 (1)](61_signed_matching_across_the_exterior_collar.md) · [the same measure, Log 59 §2](59_suzuki_continuation_and_the_signed_surplus.md)

The off-diagonal kernel of $Q_a^\circ$ is $-J(|x-y|)-\sum_n\Lambda(n)n^{-1/2}\delta(|x-y|-\log n)$, which is non-positive everywhere.

**Proposition 3.** The lowest eigenvalue $\lambda_1^\circ$ of the operator $A_a^\circ$ of $Q_a^\circ$ is simple, with a strictly positive and therefore even eigenfunction $e_1^\circ$.

*Proof.* Replacing $f$ by $|f|$ leaves the potential term unchanged and does not increase the jump term or the prime term. So $Q_a^\circ(|f|)\le Q_a^\circ(f)$, and the first Beurling–Deny criterion makes $e^{-tA_a^\circ}$ positivity preserving. Since $J>0$ on $(0,2a)$, the semigroup is irreducible, hence positivity improving. With compact resolvent, the Perron–Frobenius theorem for positivity-improving semigroups gives a simple ground state with a strictly positive eigenfunction. Parity invariance and uniqueness make it even. $\square$

With $c=\cosh(x/2)$ and $s=\sinh(x/2)$ on $[-a,a]$, $e^{\mp x/2}=c\mp s$. So $\Pi=2|c\rangle\langle c|$ on even functions and $\Pi=-2|s\rangle\langle s|$ on odd ones. This is the parity form of Log 59's pole term $2\eta|M(f)|^2$.

**Proposition 4.**
- *Even.* If $c$ is not orthogonal to the eigenspace of the second even eigenvalue $\lambda_2^\circ$, then the bottom of $A_a^{\mathrm{even}}$ is simple and lies in $(\lambda_1^\circ,\lambda_2^\circ)$.
- *Odd.* If $s$ is not orthogonal to the eigenspace of the lowest odd eigenvalue $\nu_1^\circ$, then the bottom of $A_a^{\mathrm{odd}}$ is simple and lies below $\nu_1^\circ$.

*Proof.* By Weinstein–Aronszajn, a point $\mu\notin\sigma(A^\circ)$ is an even eigenvalue exactly when $g(\mu)=1+2\langle c,(A^\circ-\mu)^{-1}c\rangle=0$. Its eigenspace is then spanned by $(A^\circ-\mu)^{-1}c$.

On $(\lambda_1^\circ,\lambda_2^\circ)$, $g$ increases strictly. It runs from $-\infty$, because $\langle c,e_1^\circ\rangle>0$, to $+\infty$, by the hypothesis. Below $\lambda_1^\circ$ it is positive, and $\lambda_1^\circ$ itself is not an eigenvalue of the perturbed operator. So the bottom is the unique root, and it is simple. Eigenvectors at $\lambda_2^\circ$ that are orthogonal to $c$ stay above it.

The odd case is the same with $1-2\langle s,(A^\circ-\mu)^{-1}s\rangle$, which decreases from $1$ to $-\infty$ on $(-\infty,\nu_1^\circ)$. Interlacing keeps every other odd eigenvalue at or above $\nu_1^\circ$. $\square$

So (O1) holds on a window as soon as the two non-orthogonality conditions hold and the even root lies below the odd one.

## 5. What window positivity requires of the pole-free part

**Proposition 5.**
- (a) If $Q_a\ge0$, then $A_a^{\circ,\mathrm{odd}}\ge0$ and $A_a^{\circ,\mathrm{even}}$ has at most one negative eigenvalue.
- (b) Suppose $\lambda_1^\circ<0<\lambda_2^\circ$ and $\nu_1^\circ>0$. Then $Q_a\ge0$ if and only if
$$
2\langle s,(A_a^{\circ,\mathrm{odd}})^{-1}s\rangle\le1
\qquad\text{and}\qquad
1+2\langle c,(A_a^{\circ,\mathrm{even}})^{-1}c\rangle\le0 .
$$

*Proof.*
- *Odd, (a).* $A^{\circ,\mathrm{odd}}=A^{\mathrm{odd}}+2|s\rangle\langle s|\ge A^{\mathrm{odd}}\ge0$.
- *Even, (a).* Two negative even eigenvalues would span a plane containing a vector orthogonal to $c$, on which $Q_a=Q_a^\circ<0$.
- *Odd, (b).* For positive definite $B$, $B-2|s\rangle\langle s|\ge0$ exactly when $2\langle s,B^{-1}s\rangle\le1$.
- *Even, (b).* The secular function $g$ of Proposition 4 is increasing on an interval around $0$ containing its root, which is the even bottom. So the bottom is $\ge0$ exactly when $g(0)\le0$. $\square$

The two conditions in (b) are Log 59's parity margins $\Delta_\pm(a)\ge0$. Write $\kappa=\langle c,(A^\circ)^{-1}c\rangle$, which is negative when the pole-free form is positive on $c^\perp$. Splitting a test as $f=(A^{\circ,\mathrm{even}})^{-1}c/\kappa+g$ with $g\perp c$ gives $\Delta_+=2+1/\kappa$, and similarly $\Delta_-=1/\langle s,(A^{\circ,\mathrm{odd}})^{-1}s\rangle-2$. Log 35 observed the single negative even mode, aligned with $\cosh(u/2)$. [Log 35](35_audited_Qlo_benchmarks_and_weinstein_structure.md)

In Weil's function-field proof, $D\mapsto-D^2$ on the Néron–Severi group has exactly one negative direction, the ample class. The pole term is the hyperbolic plane of the two rulings. Positivity of the Weil form on primitive classes is the Hodge index theorem.

Proposition 5 is the window form of that statement: $Q_a^\circ$ plays $-D^2$, and $Q_a\ge0$ forces its signature to have one negative direction. Proposition 3 supplies the ample class. Positive test functions, the analogue of effective correspondences, pair strictly positively with $e_1^\circ$.

What the surface Riemann–Roch argument supplies in Weil's proof is the remaining content: $\lambda_2^\circ\ge0$ and the two margins, uniformly in $a$. [Log 66, §5](66_arakelov_intersections_and_the_weil_form.md)

## 6. Numerics

**Method.**
- Orthonormal Legendre basis on $[-a,a]$ of size $D$, mpmath at 50–160 digits.
- The basis correlations come from the Legendre-convolution recurrence $\mathrm{conv}_{i,j+1}=\mathrm{conv}_{i,j-1}+(2j+1)G[\mathrm{conv}_{i,j}]$, in exact Legendre-series arithmetic.
- All non-pole terms collapse to one weight vector. Harmonic numbers come from $\int_{-1}^1(1-P_k)/(1-u)\,du=2H_k$. The $J_r$ moments use Gauss–Legendre quadrature, and the prime terms are point evaluations. The pole vector uses modified spherical Bessel functions.
- Zeta ordinates come from `mp.zetazero`.
- The transform is scanned with step $0.05$ and every sign change refined.

**Checks and pitfalls.**
- The assembly agrees with an independent float64 assembly to $1.2\times10^{-13}$ at $a=0.6$ and $1.2$, $D=20$.
- The recurrence is stable only for $j\le i$; recurring past $j=i$ lost more than 70 digits at $D=100$. The probe fills $j>i$ by symmetry.
- In float64 the lowest eigenvalues sit at the $10^{-14}$ rounding floor. A float64 bottom vector is then an arbitrary near-null vector. Its transform still vanishes near the low ordinates, but it carries extra spurious zeros. This is why high precision is needed.
- At $a=\tfrac12\log13$, $D=80$ suggested a squared distance from $k_a$ to $\Phi_a$ of only $7\times10^{-8}$. That was an under-resolved basis; $D=150$–$190$ gives $5\times10^{-4}$. The basis must resolve frequencies up to about $2\pi e\,e^{2a}$. Galerkin eigenvalues are upper bounds for the exact ones.

The edge windows sit just inside the prime thresholds: $a=0.3465<\tfrac12\log2$ and $a=1.2824<\tfrac12\log13$. At $a=0.3466$ and $1.2825$ the primes $2$, respectively $13$, enter through an overlap of width $5\times10^{-5}$ and shift $\lambda_1$ by $0.3\%$ and $2\%$. The other windows are $a=0.5$, $0.6931<\log2$ (so $n=4$ is excluded), $0.85$ and $1$.

$\Phi_a$ denotes $\Phi$ restricted to $[-a,a]$. "Distance" is $\sin\angle(k_a,\Phi_a)$ in $L^2$. Each row uses the largest $D$ run; every row except the last is converged in $D$ (table below).

| $a$ | primes in window | $D$ | $\lambda_1$ (even) | $\lambda_2/\lambda_1$ (even) | odd bottom $/\lambda_1$ | $\lambda_1^\circ,\ \lambda_2^\circ$ (even) | $\nu_1^\circ$ (odd) | distance to $\Phi_a$ | $\widehat k(10)/\widehat k(0)$ | error at $\gamma_1$ |
|---|---|---|---|---|---|---|---|---|---|---|
| $\tfrac12\log2$ | none | 50 | $1.33\times10^{-3}$ | $496$ | $55$ | $-1.29,\ 0.58$ | $0.085$ | $0.166$ | $0.270$ | $0.21$ |
| $0.5$ | $2$ | 50 | $9.36\times10^{-7}$ | $1.9\times10^4$ | $208$ | $-1.99,\ 0.012$ | $0.020$ | $0.135$ | $0.178$ | $5.6\times10^{-4}$ |
| $\log2$ | $2,3$ | 60 | $7.72\times10^{-13}$ | $2.1\times10^5$ | $626$ | $-2.84,\ 1.0\times10^{-7}$ | $1.1\times10^{-5}$ | $0.084$ | $0.131$ | $1.3\times10^{-9}$ |
| $0.85$ | $2,3,5$ | 100 | $4.28\times10^{-20}$ | $7.3\times10^5$ | $1.1\times10^3$ | $-3.57,\ 2.0\times10^{-14}$ | $5.3\times10^{-12}$ | $0.058$ | $0.112$ | $1.3\times10^{-16}$ |
| $1$ | $2,3,5,7$ | 160 | $5.83\times10^{-30}$ | $3.7\times10^6$ | $2.5\times10^3$ | $-4.31,\ 1.4\times10^{-23}$ | $8.0\times10^{-21}$ | $0.041$ | $0.101$ | $2.6\times10^{-26}$ |
| $\tfrac12\log13$ | $2$–$11$ | 190 | $\le3.3\times10^{-59}$ | $3.9\times10^7$ | $8.7\times10^3$ | $-5.85,\ 8.1\times10^{-52}$ | $1.4\times10^{-48}$ | $\approx0.022$ | $\approx0.089$ | $2.3\times10^{-55}$ |

For comparison, $\Xi(10)/\Xi(0)=0.07638$. In the last row the eigenvalues and their ratios are still moving with $D$; the eigenvalue entries are Galerkin upper bounds.

**D-convergence.**

| $a$ | sizes compared | $\lambda_1$ | distance$^2$ | $\widehat k(10)/\widehat k(0)$ |
|---|---|---|---|---|
| $\tfrac12\log2$ | $30\to50$ | $1.33186\to1.33177\times10^{-3}$ | $0.02751\to0.02751$ | $0.269578\to0.269576$ |
| $0.5$ | $30\to50$ | $9.41\to9.36\times10^{-7}$ | $0.01826\to0.01826$ | $0.177565\to0.177544$ |
| $\log2$ | $40\to60$ | $8.03\to7.72\times10^{-13}$ | $0.007000\to0.007006$ | $0.131289\to0.131314$ |
| $0.85$ | $50,70,100$ | $5.22,4.32,4.28\times10^{-20}$ | $0.003338,0.003345,0.003345$ | $0.112265,0.112308,0.112308$ |
| $1$ | $80,110,160$ | $7.84,6.00,5.83\times10^{-30}$ | $0.001702,0.001708,0.001708$ | $0.101101,0.101148,0.101146$ |
| $\tfrac12\log13$ | $110,150,190$ | $1.9\times10^{-50},1.0\times10^{-56},3.3\times10^{-59}$ | $2.3,4.5,5.1\times10^{-4}$ | $0.0850,0.0885,0.0893$ |

**What the numbers show.**
- *(O1) holds and strengthens.* In every window the bottom is even and simple. Both $\lambda_2/\lambda_1$ and the odd-to-even ratio grow with $a$. The two conditions of Proposition 4 hold: the cosine overlap with the second pole-free even eigenvector is $-0.11$, $4.4\times10^{-3}$, $-3.7\times10^{-8}$, $-7.1\times10^{-15}$ and $-4.8\times10^{-24}$ (sign arbitrary) through $a=1$. The interlacing $\lambda_1^\circ<\lambda_1<\lambda_2^\circ<\lambda_2$ holds; for example, at $a=1$, $-4.31<5.8\times10^{-30}<1.4\times10^{-23}<2.1\times10^{-23}$.
- *Proposition 3 checks out.* The pole-free ground state has no sign change on the quadrature grid in every run.
- *The index shadow of Proposition 5 holds.* The pole-free part has exactly one negative eigenvalue throughout. Its second even eigenvalue is positive but falls super-exponentially with $a$.
- *Zeros.* The zeros of $\widehat k_a$ match the ordinates with accuracy that improves super-exponentially in $a$.
  - At $a=\log2$ (primes 2 and 3): $\gamma_1,\dots,\gamma_5$ to $1.3\times10^{-9}$, $3.8\times10^{-7}$, $8.1\times10^{-6}$, $6.0\times10^{-4}$, $3.0\times10^{-3}$. The transform of $\Phi_a$ misses $\gamma_1$ by $0.091$ in the same window.
  - At $a=1$: $\gamma_1,\dots,\gamma_8$ to between $2.6\times10^{-26}$ and $1.8\times10^{-13}$.
  - At $a=\tfrac12\log13$: see the last paragraph of this section.
  - Every zero found, in every run, is real. This illustrates Proposition 1 but does not verify it, because a truncated polynomial space is not closed under the reflection.

  The size of these matches is no surprise once $\lambda_1$ is small: under RH, $Q_a(k)=\sum|\widehat k(\gamma)|^2=\lambda_1$. What needs Proposition 1 is that the zeros are real.
- *Toward (O2), the eigenvector approaches $\Phi$, slowly.* The comparison here is with $\Phi_a$, the limit of Connes' approximant $k_\lambda$, rather than with $k_\lambda$ itself. The distance to $\Phi_a$ falls from $0.166$ to about $0.022$, roughly like $e^{-2.2a}$. The normalized transform moves toward $\Xi$: $\widehat k(10)/\widehat k(0)-\Xi(10)/\Xi(0)$ is $0.055$, $0.036$, $0.025$ and about $0.013$ for $a=\log2$, $0.85$, $1$ and $\tfrac12\log13$. Proposition 2 needs uniform convergence on compact sets of the strip. With $|\widehat f(z)|\le e^{|\Im z|a}(2a)^{1/2}\|f\|_2$, an $L^2$ rate $o(e^{-a/2})$ suffices for this. The observed $e^{-2.2a}$ would be well inside it if it persists; six windows do not establish a rate.
- *The misfit lies along one direction.* Write $k_2$ for the second even eigenvector of $Q_a$. The weight of $\Phi_a$ on $k_2$ accounts for nearly all of the squared distance: 98.5%, 99.0%, 99.6%, 99.8% and 99.9% from $a=0.5$ to $\tfrac12\log13$. In these windows the distance to $\Phi_a$ is essentially one coefficient, $\langle\Phi_a,k_2\rangle$.

**Comparison with Connes' 50 zeros.** At $a=\tfrac12\log13$ with $D=190$, the transform of the bottom eigenvector has exactly 52 zeros in $(0,150)$. They are real and match $\gamma_1,\dots,\gamma_{52}$ in order:
- $\gamma_1$ to $2.3\times10^{-55}$, $\gamma_{10}$ to $3.8\times10^{-37}$, $\gamma_{20}$ to $3.5\times10^{-24}$, $\gamma_{30}$ to $4.4\times10^{-15}$, $\gamma_{40}$ to $2.3\times10^{-7}$;
- $\gamma_{47}=138.1160$ to $2.9\times10^{-4}$, $\gamma_{50}=143.1119$ to $5.5\times10^{-3}$, $\gamma_{52}$ to $0.037$.

Connes reports the first 50 zeros from primes below 13 with accuracies from $2.6\times10^{-55}$ to $10^{-3}$. This independent computation in a different basis agrees at the first zero and nearly reaches his range at the fiftieth. The last few accuracies are still improving with $D$.

At $D=110$ the same window showed extra real zeros at $73.09$, $82.38$ and $90.29$. They disappear at $D=190$, so they were artifacts of the smaller basis.

## 7. What this gives the operator programme

**Finite windows.** For each window with a simple bottom, $A=\widehat k_a$ is a real entire function of exponential type with only real zeros, so it lies in the Laguerre–Pólya class. On the upper half-plane $\Im(A'/A)<0$, so $E_a=A+iA'$ satisfies $|E_a(\bar z)|<|E_a(z)|$ for $\Im z>0$. When the zeros are simple, $E_a$ has no real zeros. Its de Branges space carries a self-adjoint operator (a self-adjoint extension of multiplication by $z$) whose spectrum is the zero set of $\widehat k_a$. Equivalently, there is a canonical system of the kind Suzuki studies. These are finite-window Hilbert–Pólya operators. Each needs only (O1) on its own window, not positivity. (L. de Branges, *Hilbert Spaces of Entire Functions*, 1968.)

**The limit.** Taking $a\to\infty$ needs (O2), and that is where RH sits on this route.

Positivity alone does not give the convergence of $k_a$ to $\Phi$. The standard eigenvector bound $\sin^2\angle\le(R(\Phi_a)-\lambda_1)/(\lambda_2-\lambda_1)$, with $R$ the Rayleigh quotient, is vacuous here because the minimizer beats $\Phi_a$ by many orders. At $a=1$, $R(\Phi_a)=1.16\times10^{-14}$ while $\lambda_2=2.1\times10^{-23}$.

The energy of $\Phi_a$ sits in modes far above $k_2$. At $a=1$, $k_2$ carries weight $1.7\times10^{-3}$ but only $3.6\times10^{-26}$ of the energy, and $k_3$ only $5\times10^{-23}$. So energy bounds cannot see the coefficient that carries the misfit. Granting window positivity from Alpöge's estimate, the convergence still needs its own argument.

Among the routes in these logs, this is the one that never assumes positivity. Its first half is reduced to two generic conditions, which hold robustly in every window computed. Its second half is a convergence statement.

## 8. Next steps

1. **Certify (O1) on fixed windows.** Use interval arithmetic together with a Rayleigh upper bound and a shifted positivity test of $Q_a-\mu$ on a codimension-one subspace. This is the method that certified simple lowest eigenvalues for the spline pencils of Log 29. A certified simple bottom gives, by Proposition 1, that $\widehat k_a$ has only real zeros on that window, unconditionally. [Log 29](29_audited_log8_log9_mollified_positivity_and_scaling_obstructions.md) · [Log 39 ledger](39_global_operator_audit.md)
2. **Attack (O2) through the one coefficient.** The misfit is almost entirely $\langle\Phi_a,k_2\rangle$. The tail formula $Q_a(\Phi_a)=W(\Phi_{\mathrm{ext}}*\widetilde\Phi_{\mathrm{ext}})$ follows from $W*\Phi=0$ and is unconditional. But §7 shows that this energy lives in higher modes, so a bound on $\langle\Phi_a,k_2\rangle$ has to use the structure of $k_2$ itself. Connes' prolate approximant $E(h_\lambda)$ may be closer to $k_a$ than $\Phi_a$ is, and is the next comparison.
3. **Formalize Proposition 1.** It is short: Paley–Wiener, autocorrelation invariance and simplicity. It would sit next to the existing window and cutoff files in the Lean development.

## Sources

- Connes, *The Riemann Hypothesis: Past, Present and a Letter Through Time*, §§6–7 and abstract. [arXiv:2602.04022](https://arxiv.org/abs/2602.04022)
- Connes–Consani, *Riemann–Roch for the ring $\mathbb Z$*, Theorem 1.1. [arXiv:2306.00456](https://arxiv.org/abs/2306.00456)
- Connes–Consani, *Weil positivity and trace formula, the archimedean place* (support $[2^{-1/2},2^{1/2}]$, no primes). [arXiv:2006.13771](https://arxiv.org/abs/2006.13771)
- Suzuki, local window forms and continuation. [arXiv:2611.33001](https://arxiv.org/html/2611.33001v1)
- Probe and data: [`scripts/connes_window_bottom_probe.py`](../scripts/connes_window_bottom_probe.py) · [`data/connes_window_bottom_probe.json`](../data/connes_window_bottom_probe.json)
