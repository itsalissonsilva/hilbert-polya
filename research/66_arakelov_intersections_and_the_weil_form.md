# Log 66. Arithmetic intersections and the prime-side Weil form

**Finding.** Connes and Consani already give the weighted Frobenius correspondence and its trace pairing. In the repository’s normalization its negative Hermitian part is exactly the mixed Weil form on the two-moment subspace. The geometric step still needed is an index inequality for that pairing on the square. I give two tests for attempts to obtain it from classical heights. Independent positive local heights cannot retain even the first prime crossings at all primes. An ordinary integral of finite-height vectors also misses the logarithmic self-energy at the archimedean place. Both tests work directly with the prime-side formula.

## 1. What is available geometrically

The ordinary scheme product $\operatorname{Spec}\mathbb Z\times_{\operatorname{Spec}\mathbb Z}\operatorname{Spec}\mathbb Z$ exists and is canonically $\operatorname{Spec}\mathbb Z$. It has one arithmetic direction. Connes and Consani construct a square in the category of arithmetic sites and a family of Frobenius correspondences $\Psi_\lambda$, $\lambda>0$. Their composition law has a tangential deformation in an exceptional case, so treating them as ordinary graphs of invertible maps would already lose part of their geometry. [Geometry of the Arithmetic Site, §§6–7](https://arxiv.org/abs/1502.05580)

For comparison, let $X/\mathbb F_q$ be a smooth projective geometrically connected curve of genus $g$. In the geometric surface $X\times X$ take $H=X\times\{o\}$, $V=\{o\}\times X$, and the graph $\Gamma_n$ of the $n$th power of the $q$-Frobenius. Put $D_n=\Gamma_n-H-q^nV$. Then $D_n$ is orthogonal to both rulings. The surface Hodge index makes the negative intersection form positive semidefinite on their common orthogonal complement. For $k=|m-n|$ the actual mixed intersections are

$$
-q^{-(m+n)/2}D_m\cdot D_n=
\begin{cases}
2g,&k=0,\\
q^{-k/2}\big(1+q^k-\#X(\mathbb F_{q^k})\big),&k>0.
\end{cases}
$$

For $m<n$, the graph intersection counts fixed points of $F^{n-m}$ with the additional multiplicity $q^m$. The self-intersection of $\Gamma_n$ is $(2-2g)q^n$ by its normal bundle. Subtracting the rulings accounts for the other terms. Thus one surface controls the cross terms of *every* linear combination of graphs. [Hallouin–Perret, §2.1](https://arxiv.org/pdf/1409.2357#page=6)

An **arithmetic surface** in the classical comparison is a regular proper flat model of a curve over a number field, of total dimension two. Faltings–Hriljac identify the negative admissibly corrected intersection of degree-zero divisors with the Néron–Tate pairing on the Jacobian, up to normalization. Moriwaki and Yuan–Zhang also treat higher dimensions. In Yuan–Zhang’s adelic index inequality, $\overline M$ is integrable, the polarizations $\overline L_i$ are nef with big underlying bundles, and the *geometric* intersection $M L_1\cdots L_{n-1}$ vanishes. Then $\overline M^{\,2}\overline L_1\cdots\overline L_{n-1}\le0$. On a curve their proof separates the flat height contribution and the energies of the local metric corrections. Using this theorem here requires actual classes on the same variety and their mixed intersection formula. [Faltings](https://annals.math.princeton.edu/1984/119-2/p04) · [Hriljac](https://doi.org/10.2307/2374455) · [Moriwaki](https://arxiv.org/abs/alg-geom/9403011) · [Yuan–Zhang, Theorem 3.2 and its curve case](https://web.math.princeton.edu/~shouwu/publications/hodge-index.pdf#page=12)

There is a specific connection to Alpöge. The *released* construction measures norms, divisibility, and image size of arithmetic maps. Huang interprets the evaluation of unitary cusp forms at CM data by Bost’s slope method and distinguishes the geometric inputs assumed in that exposition. In the original Lean source there is a Gram determinant of a prescribed Hermitian metric on a CM determinant line. These statements give a determinant and a height comparison. The early indicator determinant in the discovery timeline remains unidentified, and the source audit did not find an equality between any of these heights and the mixed Weil pairing. [Huang’s Arakelov interpretation](https://hexagonmath.org/pdf/2611.00833v1#page=1) · [Pinned determinant theorem and source audit](64_alpoge_determinants_and_twisted_indicator_energies.md#1-what-the-original-sources-say)

## 2. The two moments and the exact mixed pairing

For $a,b\in C_c^\infty(\mathbb R;\mathbb C)$ use the conventions

$$
M_\pm(a)=\int e^{\pm t/2}a(t)\,dt,\quad
C_{a,b}=a*\widetilde b,\quad \widetilde b(t)=\overline{b(-t)},\quad
F_a(x)=x^{-1/2}a(\log x).
$$

With $d^\times x=dx/x$, the two bidegree functionals on $F_a$ are $\int F_a\,d^\times x=M_-(a)$ and $\int F_a\,dx=M_+(a)$. Thus the pole-free tests are exactly the simultaneous degree-zero and codegree-zero tests in these coordinates. Connes and Consani write $D_{F_a}=\int F_a(\lambda)\Psi_\lambda\,d^\times\lambda$ and specify its pairing with a transposed correspondence by the one-sided counting distribution $N$. In the following calculation we extend their real-test formulas sesquilinearly. [Connes–Consani, equations (12)–(14)](https://arxiv.org/pdf/1805.10501#page=17) · [Connes–Consani–Marcolli, §7](https://arxiv.org/pdf/math/0703392#page=33)

Set $F_b^\sharp(x)=x^{-1}\overline{F_b(1/x)}$, use multiplicative convolution $\star$, and write $s(a,b)=N(F_a\star F_b^\sharp)$. For $h=F_a\star F_b^\sharp$ one has $h(e^t)=e^{-t/2}C_{a,b}(t)$. Substitution into

$$
N(h)=\sum_{n\ge2}\Lambda(n)h(n)
 +\int_1^\infty\frac{x^2h(x)-h(1)}{x^2-1}\,d^\times x
 +\tfrac12(\gamma_E+\log\pi)h(1)
$$

gives the positive-lag prime coefficient $\Lambda(n)n^{-1/2}C_{a,b}(\log n)$. The integral has numerator $e^{-t/2}C_{a,b}(t)-e^{-2t}C_{a,b}(0)$ over $1-e^{-2t}$. This fixes the gamma subtraction at the origin as well as the prime weights. Adding the reverse orientation and the two pole terms gives the identity in the repository’s convention $Q(a,b)=W(C_{a,b})$,

$$
Q(a,b)=M_+(a)\overline{M_-(b)}+M_-(a)\overline{M_+(b)}
       -s(a,b)-\overline{s(b,a)}.                                          \tag{1}
$$

Consequently on the primitive subspace $Q(a,a)=-2\Re s(a,a)$. The two orientations in (1) matter for arbitrary complex tests. The geometric interpretation reproduces all these mixed entries through its specified counting distribution. An independent sign would follow if the pairing could also be computed by an intersection theory with a proved Hodge index. [Original counting distribution, §3.1](https://arxiv.org/pdf/1805.10501#page=17) · [Repository’s one-sided Weil distribution](51_prime_side_theta_schur_complement.md)

## 3. A lower bound on any proposed independent local heights

Fix a nonzero real $g=(-\partial_t^2+1/4)h$, with $h\in C_c^\infty$ supported in an interval of length less than $\log2$. Both moments of $g$ vanish. Put $g_x(t)=g(t-x)$. The full value $Q(g_x,g_x)=Q(g,g)$ is finite and independent of $x$. For each prime $p$ put $\ell_p=\log p$. In the raw $p$-part of $Q(g_x,g_{x+m\ell_p})$, $m\ge1$, the only overlapping shift is $p^m$. Its value is exactly

$$
-\ell_p p^{-m/2}\|g\|_2^2.                                                 \tag{2}
$$

Suppose an Arakelov model assigns a positive semidefinite Hermitian form $E_p$ to each prime on the test space. Assume the sum of their diagonal values on every $g_x$ is bounded by the full energy, in the precise sense $\sum_{p\in P}E_p(g_x,g_x)\le Q(g,g)$ for all finite $P$. This would hold for an orthogonal direct sum of positive local heights with an additional positive remainder. Leave all local diagonals free, even allowing them to vary with $x$.

**Proposition.** If $\Re E_p(g_x,g_{x+\ell_p})\le-d_p$ for all $x$, with $d_p\ge0$, then $\sum_{p\in P}d_p\le Q(g,g)$ for every finite $P$. In particular the local heights cannot even reproduce (2) at $m=1$ for all primes.

**Proof.** Use the vertices $x_\epsilon=\sum_{p\in P}\epsilon_p\ell_p$, with each $\epsilon_p$ equal to zero or one. On every edge from $x$ to $x+\ell_p$ in the $p$ direction, positivity on $g_x+g_{x+\ell_p}$ gives

$$
E_p(g_x,g_x)+E_p(g_{x+\ell_p},g_{x+\ell_p})\ge2d_p .
$$

For fixed $p$ these edges cover every vertex exactly once. Sum over the edges and then over the primes, apply the full-energy bound at each vertex and divide by the number of vertices. This gives the proposition. Exact reproduction requires $d_p=\|g\|_2^2\log p/\sqrt p$, whose sum diverges, already by divergence of the sum of reciprocals of primes. The proof uses only finite test combinations. It requires neither local translation invariance nor a prescription for an archimedean diagonal, and uses no zero information.

The obstruction is quantitative. If the first crossing at each $x$ is within $e_p$ of its required value in real part, then

$$
\sum_p\left(\|g\|_2^2\,\frac{\log p}{\sqrt p}-e_p\right)_+\le Q(g,g).       \tag{3}
$$

Apply the proposition to the primes with positive summands. Thus a fixed relative accuracy better than $100\%$ at every sufficiently large prime cannot be sustained by separately positive forms of finite total energy. For the special ansatz of a scalar diagonal correction, the sharp price of the *whole* tower is $2\log p/(\sqrt p-1)$ times $\|g\|_2^2$. Sufficiency follows by expanding $\log p\sum_{m\ge1}p^{-m/2}\|f-T_{m\ell_p}f\|_2^2$. Necessity follows by testing equally weighted strings of $N$ disjoint translates of $g$, for which the normalized $m$th overlap is $(1-m/N)_+\|g\|_2^2$. The edge argument above continues to apply when the scalar-diagonal ansatz is dropped. [Earlier theta test of the single-prime square](44_joint_prime_pairs_and_theta_tests.md#a-different-attempt-at-a-positive-representation)

An arithmetic Hodge theorem can evade (3) by giving the sign of a global intersection whose local terms have either sign, or by producing positive local metric energies whose mixed entries differ from the raw prime terms. The classical flat height and vertical metric decomposition does not assert (2).

## 4. What the archimedean diagonal has to do

There is a separate check on interpreting the integral of $\Psi_\lambda$ as an ordinary integral of vectors in a positive height space. Take $h$ as above and

$$
f_T=T^{-2}(-\partial_t^2+1/4)(e^{iTt}h(t)).
$$

The supports are fixed, the pole moments vanish, and $\|f_T\|_\infty$ stays bounded. Every prime self-overlap is zero. The archimedean multiplier $a(\xi)=\Re\psi(1/4+i\xi/2)-\log\pi$ and Fourier translation give

$$
Q(f_T,f_T)=\|h\|_2^2\log T+O_h(1),\qquad T\longrightarrow\infty .          \tag{4}
$$

Indeed $\widehat f_T(\xi)=T^{-2}(\xi^2+1/4)\widehat h(\xi-T)$. On $|\xi-T|\le T/2$ use $a(\xi)=\log|\xi|+O(1)$ and expand the polynomial factor about $T$. The complementary integral is negligible by rapid decay of $\widehat h$. This uses only the digamma asymptotic. [Archimedean normalization](51_prime_side_theta_schur_complement.md) · [Digamma asymptotic](https://dlmf.nist.gov/5.11#E2)

If $f\mapsto D_f$ integrated a locally finite-variation Hilbert-valued measure against $f$ in log coordinates, $\|D_{f_T}\|$ would be bounded by $\|f_T\|_\infty$ times its variation on the fixed interval. Equation (4) contradicts equality with the Weil norm. In particular, an interpretation by finite-height classes with locally integrable norms needs a distributional replacement. Also, polarizing (4) on any $N$ orthonormal smooth $h_j$ supported in that interval gives Gram matrices $(\log T)I_N+O(1)$. One fixed $\operatorname{Jac}(X)(K)\otimes\mathbb R$ for a number field $K$ has finite dimension by Mordell–Weil and cannot carry all these Gram matrices. This rank argument leaves room for varying fields, additional metric data and infinite-dimensional correspondence spaces.

## 5. The remaining geometric step

Connes and Consani formulate a precise existence problem on the square. A primitive real class with positive self-intersection would have to give a nonzero effective representative, up to linear equivalence, of that class or its negative. An effective nonzero correspondence of the relevant kind cannot have both degrees zero. Their proposed route uses a two-dimensional Riemann–Roch argument with a quadratic intersection term. They explicitly discuss the relative trace and the regularization of the diagonal that this would require. Equation (4) gives a normalization test for that diagonal. Equation (3) determines which separate local positivity arguments would destroy the mixed pairings. [Proposed effectivity argument, §3.1](https://arxiv.org/pdf/1805.10501#page=18) · [Diagonal and index problem, §3.4](https://arxiv.org/pdf/1805.10501#page=22)

Their proved Riemann–Roch formulas on the Arakelov compactification of $\operatorname{Spec}\mathbb Z$ compute Euler characteristics of divisors on the arithmetic **curve**. Recent work identifies a Picard monoid of metrized rank-one groups, a Tate curve with parameter $p^{-1}$ at each prime, and an archimedean compactification related to twistor geometry. These provide actual geometric objects; the papers cited here do not establish the required self-intersection inequality for primitive correspondences on the square. [Riemann–Roch for the ring of integers](https://arxiv.org/abs/2306.00456) · [Arithmetic Jacobian](https://arxiv.org/abs/2602.15941) · [Absolute arithmetic curve](https://arxiv.org/abs/2606.06604) · [Absolute twistor line](https://arxiv.org/abs/2609.00299)

There is a concrete way to audit any claimed bridge from a Bost determinant to this square. Suppose real test classes are additive and an independently constructed Euler characteristic satisfies $\chi(nD_a)=\tfrac12 n^2s(a,a)+o_a(n^2)$ for the classes under study. On real primitive tests, with integral multiples wherever needed, polarization then requires

$$
\lim_{n\to\infty}\frac{\chi(n(D_a+D_b))-\chi(n(D_a-D_b))}{n^2}=-Q(a,b).   \tag{5}
$$

A proposed determinant of cohomology can be checked on the two actual families in (5), with the same geometric choices for both. An $o(n^2)$ error for each fixed pair suffices to recover its mixed coefficient. The further implication from positive self-intersection to effectivity must come from the geometry. A scalar bound on the covolume of a single evaluation map establishes neither assertion.

For the operator program, a proof of that primitive index inequality from geometry, together with (1), would give the positivity hypothesis of the existing prime-side Stone generator theorem. The two analytic tests above use neither sparse prime windows nor RH. They identify restrictions on a geometric construction and supply no independent global index inequality or self-adjoint generator. [Operator theorem](../Lean/HilbertPolya/PrimeDilationFromWindows.lean#L44)
