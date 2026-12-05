# Log 65. Prime windows give the sign of every twisted interval energy

**Theorem.** Assume Alpöge’s untwisted sparse prime-window estimate in the conductor-one normalization below. For the full zeta Weil distribution $W$, including its pole terms,

$$
A_L(\omega)=W\!\left((1-|v|/L)_+e^{i\omega v}\right)\ge0
\qquad(L>0,\ \omega\in\mathbb R).
$$

In particular $L_j=j$ is a common sequence. The length $L$ of the interval test is independent of the location of the arithmetic windows. The proof applies those windows to distant translates of the actual triangle, keeps its three corner terms, and uses the exact arithmetic theta identity. Neither RH nor positivity of the Weil form is an input. This is a mathematical deduction from the window estimate. [Arithmetic source and quantifiers](57_independent_audit_of_log55.md#1-the-exact-lean-input) · [Definition of the energy](64_alpoge_determinants_and_twisted_indicator_energies.md#2-what-an-indicator-estimate-could-give)

## 1. The cancellation for the actual interval indicator

Put $b_L(v)=(1-|v|/L)_+$ and $C(v)=b_L(v)\cos(\omega v)$. Evenness of $W$ gives $A_L(\omega)=W(C)$. Write

$$
G(x)=\sum_{n\le x}\Lambda(n)(x/n-1)-x\log x+(1+\gamma_E)x,\qquad
H(t)=e^{-t/2}G(e^t),\qquad
p=\sum_{n\ge2}\frac{\Lambda(n)}{\sqrt n}\delta_{\log n}.
$$

The hypothesis gives, for every $\eta>0$, arbitrarily large $Y$ such that $G(e^t)\le e^{(1/2+\eta)t}$ for every $Y\le t\le3Y/2$. We use the following consequence proved in Log 55. For each $\varepsilon>0$ and fixed $D>0$, arbitrarily large such windows satisfy

$$
\int_{T-D}^{T+D}|H(t)|\,dt\ \ll_{\varepsilon,D} e^{\varepsilon T}
\qquad (6Y/5\le T\le61Y/50).                                             \tag{1}
$$

The lower tail in (1) is essential. Log 55 obtains it by integrating $H$ against a positive gamma density centered near $T$. Cauchy’s estimate for the ramp transform bounds the signed integral, the one-sided window controls $H_+$, and $|H|=2H_+-H$ bounds the absolute integral. Its Cauchy disk is certified by the real theta moments and the Euler product. This uses no assumption on the other zeros. [Signed gamma moment and window estimate, equations (3)–(5)](55_arithmetic_transfer_to_the_weil_generator.md#3-the-one-sided-estimate-controls-all-mixed-prime-correlations)

Set $B(T)=(W*C)(T)$. On $t>0$ one has $(\partial_t^2-1/4)H=p-e^{t/2}\,dt$, by the derivative jumps of the ramp. The density of $W$ on this half-line, apart from $-p$, is $e^{t/2}+e^{-t/2}-e^{-t/2}/(1-e^{-2t})$. For $T>L$, the convolution sees only positive lags, so these identities give

$$
B(T)=-\int_{[-L,L]}H(T-v)\,\mu(dv)
      -\int_{-L}^L \frac{e^{-5(T-v)/2}}{1-e^{-2(T-v)}}\,C(v)\,dv,
\qquad \mu=C''-C/4.                                                      \tag{2}
$$

The continuous part of the prime measure cancels the growing pole. The decaying pole cancels the first exponential in the gamma kernel. Both cancellations take place before any inequality, including for indicators whose two pole moments are nonzero. The convolution identity holds pointwise since $H$ is continuous and $\mu$ is a finite measure. [Full prime-side formula](51_prime_side_theta_schur_complement.md) · [Suzuki, equation (1.2)](https://arxiv.org/html/2611.33001v1#S1)

The exact signed measure is

$$
\mu=\frac{\cos(\omega L)}{L}(\delta_{-L}+\delta_L)-\frac2L\delta_0
 +\left[\frac{2\omega}{L}\operatorname{sgn}(v)\sin(\omega v)\,1_{\{|v|<L\}}
       -(\omega^2+1/4)C(v)\right]dv .
$$

In particular $\|\mu\|_{\rm TV}\le 4/L+4|\omega|+L(\omega^2+1/4)$. An upper bound on $H$ at an endpoint gives no common sign for the three atomic contributions. Integration in the translate variable puts all three under (1). Indeed $\int_T^{T+1}|H(t-v)|\,dt\le\int_{T-L-1}^{T+L+1}|H(t)|\,dt$ for $|v|\le L$. The second integral in (2) is $O_L(e^{-5T/2})$ for $T>L+1$. Hence on the intervals in (1),

$$
\sup_{\omega\in\mathbb R}\frac{1}{1+\omega^2}
   \int_T^{T+1}|(W*C)(t)|\,dt\ \ll_{\varepsilon,L} e^{\varepsilon T}.      \tag{3}
$$

The same windows work for the entire frequency axis. The placement of the absolute value matters. In (3) it follows the cancellation in (2). The sign at the origin will come from the theta identity.

## 2. Transfer from the distant windows back to the origin

Write $M(z)=\xi(1/2+z)$, $h=M'/M$, $J(z)=\int C(v)e^{-zv}\,dv$, and let $k$ be the exact even theta kernel with bilateral Laplace transform $M$. The causal part $\mathcal A$ of $W=\mathcal A+\check{\mathcal A}$ satisfies $\mathcal L\mathcal A=h$ for $\Re z>1/2$. Applying the Euler and digamma formulas to $k$ gives $\mathcal A*k=-t k(t)$ and $\check{\mathcal A}*k=t k(t)$, hence $k*W=0$. The kernel and its derivatives decay doubly exponentially. [Prime-side derivation of both identities](51_prime_side_theta_schur_complement.md)

The triangle is Lipschitz. In $\mathcal A*C$ its first difference cancels the $O(1/t)$ gamma singularity at zero. Dominated convergence gives a continuous function, including at the corners. Globally $|B(t)|\ll_L(1+\omega^2)(1+|t|)^2e^{|t|/2}$ by the trivial prime bound and the explicit pole terms. Put

$$
B_+=1_{[0,\infty)}B,\qquad
E=\mathcal L(k*B_+),\qquad F_U(z)=\int_0^U B(t)e^{-zt}\,dt.
$$

For $t<0$ the convolution defining $k*B_+$ involves opposite half-lines. For $t>0$ use $k*B=0$ to replace the positive half-line by the negative one with a minus sign. The resulting tails decay faster than every exponential. Thus $E$ is entire. The difference $B_+-\mathcal A*C$ is supported in $[-L,L]$ since $C$ is even and compactly supported. Its transform $E_0$ is entire. Initially on $\Re z>1/2$, and hence by analytic continuation,

$$
E=J M'+M E_0 .                                                           \tag{4}
$$

Fix any compact contour $\Gamma$ in $\Re z>0$. Estimate (3) gives cutoffs $U$ for which

$$
\sup_{\omega\in\mathbb R}\sup_{z\in\Gamma}
 \frac{|M(z)F_U(z)-E(z)|}{1+\omega^2}\ \longrightarrow\ 0 .               \tag{5}
$$

Here are the details for the unit-interval estimate. Take $U=121Y/100$, $\kappa=1/250$, and $0<\delta\le\Re z\le b$ on $\Gamma$. Comparing $k*(1_{[0,U]}B)$ with $1_{(-\infty,U]}(k*B_+)$ gives two integrals where the convolution variables lie on opposite sides of $U$. Put $r=|t-U|$ and $s=|u-U|$, where $u$ is the argument of $B$. The absolute kernel is $|k(r+s)|$. For $s\le\kappa U$, break the $s$ integral into unit intervals. The interval locations, including a one-unit margin, lie inside (1) for large $Y$. By (3) the contribution after division by $1+\omega^2$ is at most a constant times

$$
e^{-\delta U+\varepsilon(1+\kappa)U}
\sum_{j\ge0}\int_0^\infty e^{br}
   \sup_{j\le s\le j+1}|k(r+s)|\,dr .
$$

The sum is finite. Take $\varepsilon<\delta/[2(1+\kappa)]$. For $s>\kappa U$, double exponential decay of $k(r+s)$ dominates the global bound for $B$ and the exponential contour weight. The omitted tail of $k*B_+$ has the same decay after normalization. This proves (5). The cutoff depends on the contour and the fixed support length, and is independent of frequency. [Cutoff comparison for smooth tests, equations (7)–(8)](55_arithmetic_transfer_to_the_weil_generator.md#4-from-those-intervals-to-a-sign-for-a-fixed-test)

## 3. The sign for the unsmoothed boxes

Take the positively oriented rectangle with vertical sides at $\pm1$ and heights $\pm R$ avoiding roots of $M$ on the horizontal edges. Denote the integral of $Jh$ around it, divided by $2\pi i$, by $I_R$. Choose $0<d<1$ so that the vertical lines at $\pm d$ avoid its roots up to this height. On the boundary of the right outer rectangle $[d,1]+i[-R,R]$, (4)–(5) approximate $Jh+E_0$ uniformly, for each fixed frequency, by the entire functions $F_U$. Its contour integral is therefore zero. The reflected left rectangle contributes zero by oddness of $Jh$. Only the central rectangle is needed to evaluate $I_R$.

On the imaginary axis, defining $P_L(x)=\int_0^L e^{-ixu}\,du$ gives

$$
J(i\tau)=\frac{|P_L(\tau-\omega)|^2+|P_L(\tau+\omega)|^2}{2L}\ \ge 0.
$$

Since $C$ is real and even, $J'(i\tau)$ is purely imaginary. Taylor’s formula and $|C|\le b_L$ give $\Re J(x+i\tau)\ge-K_L x^2$ for $|x|\le1$, where $K_L=\tfrac12\int_{-L}^L v^2e^{|v|}b_L(v)\,dv$. The residue of $Jh$ at a root $w$ is its multiplicity times $J(w)$. If $N_R$ is the number of roots with multiplicity in the full rectangle, conjugation and the residue theorem give $I_R\ge-K_L N_R d^2$. The left side is independent of $d$. Sending admissible $d$ to zero at fixed $R$ proves $I_R\ge0$. This estimate allows roots anywhere in the rectangle.

For completeness the sharp corners still permit inversion. Since $C''$ is a finite measure, on $|\Re z|\le1$ one has $|J(z)|\ll_L(1+\omega^2)/(1+|\Im z|^2)$. The theta bound and Jensen’s formula give the unconditional global count $N(r)\ll r\log(2+r)$ for roots in $|z|\le r$. For large $n$, exclude from $[n,2n]$ intervals of radius $(\log n)^{-2}$ around imaginary parts of roots of modulus at most $6n$. Their total length is $O(n/\log n)$. Choose $R$ outside them. On both horizontal edges the genus-one logarithmic derivative of $M$ is $O(n\log^3 n)$. Each nearby reciprocal denominator costs at most $(\log n)^2$, and the regularized distant terms cost $O(n\sum_{|w|>6n}|w|^{-2})=O(\log n)$ in total. Thus the horizontal integrals divided by $1+\omega^2$ are $O_L((\log n)^3/n)$. [Theta growth and canonical product used in the smooth contour proof](55_arithmetic_transfer_to_the_weil_generator.md#4-from-those-intervals-to-a-sign-for-a-fixed-test)

Write $R_n$ for the chosen heights. On the vertical line $\Re z=1$, the Euler and gamma formulas give $h(z)=O(\log(2+|\Im z|))$. The product $Jh$ is integrable there. Bilateral inversion at the continuous value $(\mathcal A*C)(0)$ and oddness of $Jh$ yield

$$
\lim_{n\to\infty} I_{R_n}
 =2\int_{(1)}J(z)h(z)\,\frac{dz}{2\pi i}
 =2(\mathcal A*C)(0)=(W*C)(0)=A_L(\omega).
$$

This proves the theorem on the stated indicator family without mollifying its endpoints. All frequencies are included at **each** $L$. There is no diagonal selection over frequencies.

## 4. The signed prime estimate and its scope

Writing $\operatorname{sinc}(y)=\sin(y)/y$ with value one at zero, $a(\xi)=\Re\psi(1/4+i\xi/2)-\log\pi$, and $z_\omega=1/2+i\omega$, the resulting inequality explicitly reads

$$
2\sum_{n\le e^L}\frac{\Lambda(n)}{\sqrt n}\,b_L(\log n)\cos(\omega\log n)
\ \le\
\int_{\mathbb R}a(\xi)\,L\operatorname{sinc}^2\!\left(\frac{L(\xi-\omega)}2\right)
  \frac{d\xi}{2\pi}
+\frac4L\Re\frac{\cosh(z_\omega L)-1}{z_\omega^2}.
$$

The two terms on the right are the gamma and pole contributions respectively. Log 64’s oscillation compares $A_L(\omega)$ with $A_L(0)$ and is compatible with both being nonnegative. Equation (1) of that log now represents the full Weil form on smooth tests as a limit of squared norms in the positive measures $A_j(\omega)d\omega/(2\pi)$. [Mixed-test transfer](64_alpoge_determinants_and_twisted_indicator_energies.md#2-what-an-indicator-estimate-could-give)

The logical strength enters at (5). For $\omega=0$, $J(z)=2(\cosh(Lz)-1)/(Lz^2)$ has no off-axis zeros. If $M$ had a root $w$ with $\Re w>0$, integrating (4)–(5) around a small circle enclosing just $w$ would force its multiplicity times $J(w)$ to vanish. The proof of the energy sign uses the aggregate rectangle argument without assuming such exclusion. Consequently this settles Log 64’s estimate from the arithmetic windows and the exact theta identity. It does not supply a separate determinant construction. The new sharp-indicator deduction has not been formalized in Lean. [Logical audit of the cutoff argument](57_independent_audit_of_log55.md#3-where-zero-exclusion-first-becomes-available)
