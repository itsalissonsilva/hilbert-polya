# Log 59. Suzuki’s continuation bound and the signed prime surplus

## What this establishes

The question is whether the prime-side Weil form can lose positivity when the allowed support of a test function grows. Suzuki proved that RH is equivalent to a uniform bound on all real Fourier evaluations up to every finite candidate endpoint. We show that **one fixed exponential moment already detects any such loss**. The theta identity then gives an exact formula for the smallest Weil energy among tests with that moment equal to one. [Suzuki, Theorem 1.3 and its proof](https://arxiv.org/html/2611.33001v1#S3)

The lower bound proved here still tends to zero at a hypothetical first endpoint. For example, if the endpoint has a one-dimensional null space, the bound allows the minimum energy to fall like the square of the remaining distance. A proof that a positive amount of energy survives all the way to each finite endpoint would establish global Weil positivity and supply the hypothesis of the existing operator theorem. That uniform lower bound remains open. The estimates in this log are mathematical arguments on paper. The Lean development separately checks the operator theorem from positivity and the deduction from sparse prime windows. [Operator theorem](../Lean/HilbertPolya/PrimeDilationFromWindows.lean) · [Lean audit](../Lean/verification/revised-operator-audit.txt)

## 1. One exponential moment detects loss of coercivity

Let $Q_a(f,g)=W(f*\widetilde g)$ on functions supported in $[-a,a]$, with $W$ the full prime-side Weil distribution and $\widetilde g(x)=\overline{g(-x)}$. Write $A_a$ for the self-adjoint operator of this closed local form and $\lambda_a=\inf\sigma(A_a)$. Coercivity means $\lambda_a>0$. The form domain consists of the supported $L^2$ functions with $\int\log(2+|t|)|\widehat f(t)|^2\,dt<\infty$. Its inclusion in $L^2(-a,a)$ is compact. Use $\widehat f(z)=\int f(x)e^{izx}\,dx$. [Suzuki, §2.1](https://arxiv.org/html/2611.33001v1#S2.SS1)

Set $w=i/2$, $M(f)=\widehat f(w)=\int e^{-x/2}f(x)\,dx$, and, for $\lambda_a>0$, define $P_a=\sup_{f\ne0}|M(f)|^2/Q_a(f,f)$. For every finite $R$ there is $\delta_R>0$ such that

$$
\frac{\delta_R^2}{\lambda_a}\le P_a\le\frac{2\sinh R}{\lambda_a}
\qquad(0<a<R,\quad 0<\lambda_a\le1).
$$

To prove the lower bound, take any unit test of energy at most one. Its transform $F$ can have a zero $\alpha$ in the upper half-plane reflected by replacing $F(z)$ with $(z-\bar\alpha)F(z)/(z-\alpha)$. The apparent pole is removable. Paley–Wiener preserves the support bound, and equality of the real-axis moduli preserves the logarithmic norm and the entire autocorrelation. Hence every term of $Q_a$ is preserved.

Some finite set of reflections gives $|F(w)|\ge\delta_R$ uniformly over these tests, where $F$ here denotes the reflected transform. Otherwise take a sequence for which the supremum over reflections tends to zero. The gamma multiplier grows as $\log(2+|t|)+O(1)$, and the pole and prime terms on $[-R,R]$ are $L^2$-bounded. The unit tests thus have uniformly bounded logarithmic norm, independently of $\lambda_R$. Compactness supplies an $L^2$ limit of norm one after passing to a subsequence. The transforms converge locally uniformly to its nonzero transform. Choose a closed disk about $w$ in the upper half-plane on whose boundary the limit is nonzero. For each sufficiently late transform reflect all its zeros inside the disk. Each reflection increases its boundary modulus, and the reflected transform is zero-free on the disk. The minimum-modulus principle now gives a common positive lower bound at $w$, a contradiction. All reflected zeros in this proof belong to test functions.

Apply the result to a unit lowest eigenfunction. The upper bound follows from $\|e^{-x/2}\|_{L^2(-R,R)}^2=2\sinh R$. Since $|\widehat f(t)|^2\le 2R\|f\|_2^2$ for real $t$, the squared norms of all real evaluations are bounded by $2R\max(1,P_a/\delta_R^2)$. A bound on $P_a$ uniform in $a<R$ would therefore give Suzuki’s continuation bound at $R$.

## 2. The two signed margins

Let $N_a$ denote the gamma term minus the two oriented prime sums. For parity $\eta=+1$ (even) or $-1$ (odd), the pole term is $2\eta |M(f)|^2$. Define

$$
\Delta_\eta(a)=\inf_{\substack{f(-x)=\eta f(x)\\M(f)=1}}Q_a(f,f)
              =\inf_{\substack{f(-x)=\eta f(x)\\M(f)=1}}N_a(f)+2\eta .
$$

The even and odd subspaces are orthogonal for $Q_a$. Consequently $P_a=\Delta_+(a)^{-1}+\Delta_-(a)^{-1}$ when $\lambda_a>0$, by taking the squared dual norm of $M$ on the orthogonal sum. Thus a positive lower bound on both margins up to $R$ suffices. Failure in even a single parity would obstruct continuation.

Choose a theta null function $u$ of the required parity, so $W*u=0$. For even tests take the arithmetic theta kernel $k$. For odd tests take $u(x)=k(x-L)-k(x+L)$ with $L$ large enough that $k$ is strictly decreasing on $[L-R,\infty)$. The odd function has a fixed nonzero sign on $(0,R)$, and its interior exponential moment is nonzero. The theta series gives the eventual strict decrease. The null identity follows from the Euler product in its region of absolute convergence and the theta transform. [Log 51, §1](51_prime_side_theta_schur_complement.md)

Put $v=\mathbf1_{(-a,a)}u$, $e=u-v$, and $m=M(v)$. The cutoffs are admissible since a finite jump gives $O(1/|t|)$ Fourier decay here. Define the interior forcing from the exterior tail by

$$
b_a(x)=\int_{|x+h|\ge a} u(x+h)\,d\mu(h),\qquad
d\mu(h)=\frac{e^{-|h|/2}}{1-e^{-2|h|}}\,dh+
\sum_{n\ge2}\frac{\Lambda(n)}{\sqrt n}
   \bigl(\delta_{\log n}+\delta_{-\log n}\bigr)(dh).
$$

For an interior test $g$ of the same parity with $M(g)=0$, both pole moments vanish. The supports of $e$ and $g$ have disjoint interiors, so the diagonal term vanishes too. The arithmetic formula gives $Q(e,g)=-\langle b_a,g\rangle_{L^2}$, with the inner product linear in its first argument. The gamma crossing has at most a logarithmic boundary singularity, and the prime sum converges there by the decay of $u$. The calculation extends from smooth interior tests by form continuity. Pairing $W*u=0$ gives $Q(v,g)=\langle b_a,g\rangle$ and $Q(v,v)=Q(e,e)$. For the latter identity one can smooth $v$ and $e$ by the same compact approximate identity and pass to the limit using the logarithmic norm and the exponential tail decay. [Suzuki, equation (1.2) and Lemma 2.1](https://arxiv.org/html/2611.33001v1#S2.SS1)

Every normalized test is $(v+g)/m$. Minimizing over the complex coefficient of each possible $g$ gives

$$
|m|^2\Delta_\eta(a)=Q(e,e)-
\sup_{\substack{g\ne0,\;M(g)=0\\g(-x)=\eta g(x),\;\mathrm{supp}\,g\subset[-a,a]}}
\frac{|\langle b_a,g\rangle|^2}{Q_a(g,g)} .
$$

This identity retains the cross terms between all prime jumps and the gamma term. The subtracted term can be strictly positive. Near $a$ the gamma contribution to $b_a(x)$ is $\tfrac12u(a)\log(1/(a-x))+O_a(1)$, while the prime contribution is bounded. Since $u(a)\ne0$, this functional is independent of the bounded moment weight on the parity subspace. Some zero-moment correction therefore lowers the energy. If at $R$ that parity carried a null vector $f_*$ with $M(f_*)=1$, the specific correction $g=v-mf_*$ would satisfy $Q_R(g,g)=Q_R(v,v)=\langle b_R,g\rangle$. It would use the entire exterior energy.

## 3. How rapidly could a margin vanish?

Suppose $R$ is a finite first endpoint. Then $\lambda_a>0$ for $a<R$, $\lambda_R=0$, and $E=\ker A_R$ has finite dimension $d\ge1$. Let $\gamma_R>0$ be the spectral gap on $E^\perp$. These are properties of the local operator at a hypothetical endpoint. They use no zero-location assumption. [Suzuki, §3](https://arxiv.org/html/2611.33001v1#S3)

For $h=2(R-a)/d$, take the $d+1$ translates of $f$ by $(j-d/2)h$, $0\le j\le d$. They all fit inside $[-R,R]$. Choose coefficients with $\sum_j|c_j|^2=1$ so their combination $Tf$ is orthogonal to $E$. Translation preserves the autocorrelation. The triangle inequality in the endpoint seminorm and Cauchy–Schwarz on the coefficients give $\gamma_R\|Tf\|_2^2\le Q_R(Tf,Tf)\le(d+1)Q_a(f,f)$.

Set $n=\lfloor 2R/h\rfloor+1$ and let $\tau_h$ denote translation by $h$. For a function $s$ of support length at most $2R$, $\tau_h^ns$ and $s$ have disjoint supports. Factoring $\tau_h^n-z^n$ and bounding the other factor by $\sum_{j=0}^{n-1}|z|^j$ gives

$$
\|(\tau_h-z)s\|_2\ge \frac{\max(1,|z|)}n\|s\|_2 .
$$

Apply this to the factors of $P(X)=\sum c_jX^j$, removing the common centering translation. All intermediate supports have length at most $2a+dh=2R$. For degree $q$ and roots $z_j$, $1\le\sum|c_j|\le |c_q|\prod(1+|z_j|)$. Hence $\|Tf\|_2\ge(2n)^{-d}\|f\|_2$. Combining this with $|M(f)|^2\le2\sinh R\,\|f\|_2^2$ proves

$$
\Delta_\eta(a)\ge\frac{\gamma_R}{(d+1)\,2\sinh R}\,(2n)^{-2d}
\ \ge\ c_R(R-a)^{2d}\qquad(0<a<R,\ \eta=\pm1).
$$

The factor $R-a$ measures how far the translates can spread. For a smooth test the $d$th difference of translates already has $L^2$ norm $O(h^d)$, so this argument loses strength as the support fills the interval. The arithmetic question left by §2 is whether, for each finite candidate $R$, the exterior energy minus the optimal interior correction stays at least $c_R'|m|^2$ with $c_R'>0$ independent of $a<R$ in both parities. A proof of this inequality at every such $R$ would rule out a first endpoint. The power bound permits one.
