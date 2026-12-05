# Audit of Log 49 and the global self-adjoint Weil dilation generator

**Verdict, 3 December 2026.** The completed Weil space carries the required self-adjoint generator. The arithmetic input missing from Logs 48–49 is available in Levent Alpöge's proof with Claude, released on 20 November 2026. The argument below uses an upstream one-sided prime-sum theorem and its zero-detection lemma. Applied to the repository's exact pairing, they give global positivity and the identity \(E(v)=E(0)\) for every real \(v\). Log 49's Green identity and its two bilinear majorants did not themselves prove that identity. The construction gives a spectral realization using externally proved arithmetic. An independent derivation of zero reality from the repository's dilation or theta estimates alone remains unavailable here. [Author's announcement](https://alpo.ge/remark.pdf) · [Independent verification of the original proof](https://math.mit.edu/~drew/grh/) · [Verification of the shorter proof used below](https://math.mit.edu/~drew/shortgrh/)

## Audit of the orbit and Green identities

Write \(z_\rho=(\rho-\tfrac12)/i\), \(G=\widehat g\) for the dyadic seed, and \(\nu=\sum_\rho m_\rho|G(z_\rho)|^2\delta_{\Im z_\rho}\), summing over distinct nodes. Before invoking the external theorem, \(\nu\) is a finite positive even measure on \([-1/2,1/2]\). The seed detects every nonreal node: its sinc factors have only real zeros, their product converges to a nonzero value away from those zeros, and its two polynomial zeros correspond to \(s=0,1\). Consequently for *any one* \(v\ne0\),
\[
 E(v)-E(0)=2\int\sinh^2(vy)\,d\nu(y).
\]
Even a one-time upper bound \(E(v)\le E(0)\) would suffice. Log 49's subexponential criterion is valid. Its classical Vinogradov–Korobov bound also follows as stated by balancing the dyadic height tail \(e^{-cY^2}\) against \(e^{-cvY^{-2/3}(\log Y)^{-1/3}}\). It describes what those inputs prove; it is superseded by the exact identity below. [Log 49, Propositions 1–2](49_dilation_orbit_energy_and_green_obstruction.md) · [Vinogradov–Korobov estimate](https://arxiv.org/abs/1910.08205)

**The boundary cancellation.** Put \(b=1/2\), \(F=|G|^2\), \(u=\log|\Xi|\), and use Log 49's \(M,Q_0\). The distributional identity \(M'=\nu-Q_0\,dy\) has the correct signs. It follows by integrating \(F\Delta u-u\Delta F\) in the horizontal variable, using \(\Delta u=2\pi\mu\) and \(\Delta F=4|G'|^2\). Smooth horizontal cutoffs give the same identity without choosing contours avoiding every zero. One justification for removing them uses the paired Hadamard product: on a unit interval near horizontal coordinate \(n\), zeros of modulus at most \(2(n+b+2)\) give a polynomial bound for the horizontal \(L^1\) norm of \(u\), since each log singularity is integrable uniformly in the height of the slice. The other product factors are bounded in aggregate by \(O((1+n)^2\sum_{|z_\rho|>2(n+b+2)}m_\rho/|z_\rho|^2)\). The test and its derivatives decay faster than any power there. This also explains why a pointwise bound for \(\log|\zeta|\) arbitrarily close to zeros is unnecessary.

Take the right-continuous representative of \(M\) on the positive half-line. Its central jump is \(2M(0+)=\nu(\{0\})\). Since \(Q_0<0\) in the strip, for \(0<y<b\)
\[
 M(b)-M(y)=\int_y^b|Q_0(t)|\,dt+\nu((y,b]).
\]
The exact residual in the integrated identity is therefore
\[
 E(v)=E(0)+4v\int_0^b\sinh(2vy)\,\nu((y,b])\,dy.                 \tag{1}
\]
One can verify (1) directly by integrating the derivative of \(\cosh(2vy)-1\) against the positive tail and using evenness. The \(M\)-integral and the \(Q_0\)-integral **jointly** cancel the smooth boundary contribution. Requiring \(M\) alone to cancel it to \(O(e^{2\beta v})\), as suggested in §3.4, imposes a false intermediate requirement. Even when all nodes are real, the uncancelled smooth term from dropping \(Q_0\) has size comparable to \(e^v/v\): \(Q_0(b)<0\), and \(Q_0\) is continuous at \(b\).

**Finite primes and numerical scope.** The five terms \(2,3,4,5,7\) in the prime part of the boundary flux are correct. For \(b>1/2\) the Euler expansion converges absolutely, and the Fourier support of both \(|G(\cdot+ib)|^2\) and its \(b\)-derivative is contained in \([-2,2]\). The identity extends to \(b=1/2\) by a trace limit. At the principal pole the zero of \(G\) controls the separate archimedean term. At infinity one can use the paired-product horizontal bounds above, with the horizontal integral of each near-zero normal derivative bounded by the \(L^1\) norm of a Poisson kernel, and the rapid test decay. The five-prime result identifies an exterior projection. It does not locate an individual larger prime's contribution to the interior energy. The shifted-Gaussian example in (13) validly tests evenness, positivity, decay and the strip majorization. It does not satisfy the full arithmetic theta formula. The numerical script uses 60 zero pairs, 24 sinc factors and finite quadratures. Its quoted agreement is a consistency check without a certified total error or attribution of all the error to one cutoff. [Log 49, Theorem 23](49_dilation_orbit_energy_and_green_obstruction.md) · [Verification script](../scripts/verify_green_orbit_energy.py)

## Audit of the bilinear obstructions

The two Cauchy–Schwarz estimates in Log 49 discard different cancellations. The row majorant in §4.1 dominates the sum of the absolute values on \(D<r<2D\). The column majorant in §4.2 retains the inner divisor sum but then takes its squared modulus. The Mellin evaluation \((1-M_D(\rho)\zeta(\rho))\mathcal Mh(\rho)=\mathcal Mh(\rho)\) proves a genuine lower bound for that majorant at every detected zero. These statements constrain the specified majorants. They impose no lower bound of that size on the original signed \(T(x)\).

Two qualifications matter for Theorem 24. Choose its cutoff \(\psi\ge0\) everywhere, with \(\psi\ge1\) on \([1,2]\). At the subpower scale \(q=\exp((\log x)^{2/3})\), the displayed fixed-power tail \(D(y/D)^{-B}\) alone does not justify an \(O(x^{-B})\) truncation of the Mellin integral at \(y=Dq^{1-a}\). The proof is repairable. For \(y/D\ge2\) in the large-\(D\) range, Log 43's actual Poisson estimate gives
\[
 |\mathcal J_D(y)|\ll D\exp[-c\log^2(y/D)] .
\]
Indeed the \(r=1\) identity term \(h(1/y)\) vanishes there, and each sum over the free divisor with \(d\le D\) has scale \(y/d\ge y/D\). Integrating against \(y^{-\Re\rho-1}\) on the omitted tail now gives \(O_B(x^{-B})\) for both schedules, since \((\log q)^2/\log x\to\infty\) and \(a<1\) is fixed. The Poisson zero-frequency and Mellin lower bound in (16)–(17) survive this repair. Also, Mellin–Plancherel yields the norm with weight \(|\mathcal Mh(\sigma+it)|^2\). Dropping that weight would change the claimed mollification problem. In the notation of the log the complex value is \(\mathcal Mh(\rho)=G(z_\rho)^2\); conjugating the node preserves its modulus. [Log 43, Lemma 1](43_vaughan_prime_sum.md) · [Log 49, Theorem 24](49_dilation_orbit_energy_and_green_obstruction.md)

## Arithmetic input and its direction of implication

I checked the theorem statements, their application and the independent verification records. I did not rerun the Lean builds. Andrew Sutherland's records report a sandboxed build, matching against Mathlib's statements, standard axioms only, and acceptance of the exported terms by independent kernels. The following citations point to the readable edition at the specific commit covered by those checks. This matters because deriving a prime bound *from* spectral reality and then using it to justify spectral reality would be circular. [Original verification](https://math.mit.edu/~drew/grh/) · [Shorter proof, commit and verification logs](https://math.mit.edu/~drew/shortgrh/)

Specialize the external estimate to \(q=18480\). For each prime \(d\equiv9239\pmod q\), let
\[
 R_d(x)=\sum_{\substack{n\le x\\n\equiv1\bmod q}}
 \Lambda(n)\bigl(1-(n/d)\bigr)(1/n-1/x)-\frac{\log x}{\varphi(q)}-c_{q,d},
\]
where \((n/d)\) is the Legendre symbol and \(c_{q,d}\) is the constant making the remainder tend to zero. The theorem in the checked edition states that, for each \(\varepsilon>0\) and each such \(d\),
\[
 R_d(x)\le x^{-1/2+\varepsilon}\qquad\text{for all sufficiently large real }x.   \tag{2}
\]
Its arithmetic input bounds the same corrected lattice covolume above and below. Cancellation of their common main term bounds the prime remainder; the number of lifts supplies a divisor at least \(\sqrt{x}\). This estimate is proved *before* the zero-free half-plane is deduced. It concerns a family of twisted prime sums and is distinct from the dyadic seed estimate of Log 41. [Covolume inequality](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/MainInequality.lean) · [One-sided prime estimate](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/OneSidedBound.lean)

Here is the specialization that supplies the sign. If \(\rho\) were a zeta zero with \(\Re\rho>1/2\), choose \(1/2<\beta<\Re\rho\), and take \(\varepsilon=\beta-1/2\) in (2). The proved one-sided criterion applies because \(8\mid q\), \(9239\equiv7\bmod8\), and \(\gcd(9239,18480)=1\). It excludes a zero at \(\rho\ne1\) of every \(L\)-function modulo \(q\). The criterion uses an auxiliary prime in the indicated class to eliminate twisted zeros in the box containing \(\rho\); the Landau argument then forces the sum of untwisted zero orders at \(\rho\) to vanish. This auxiliary nonvanishing is established in the external proof. It does not impose a zero-free hypothesis on zeta. For the principal character the \(L\)-function equals \(\zeta(s)\prod_{p\mid q}(1-p^{-s})\) away from the pole. This contradicts the proposed zeta zero. The functional equation excludes a nontrivial zero to the left by reflection. Thus every \(z_\rho\) in the actual Weil formula is real. [Zero-detection lemma and hypotheses](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/Zeros/Criterion.lean)

In Log 49 this gives \(\nu=E(0)\delta_0\). Consequently \(E(v)=E(0)\) and \(M(y)=E(0)/2+\int_0^y|Q_0(t)|\,dt\) for \(0<y\le1/2\). It also closes the earlier fixed-seed question. In Log 41 equation (6), the zero terms now have unit-modulus phases and absolutely summable coefficients \(m_\gamma|G(\gamma)|^2\). Thus \( |S(A)|\le E(0)+O_g(e^{-5A/2})\) as \(A\to\infty\) and \(|T(x)|\ll_g\sqrt{x}\). This bound for the signed sum is compatible with the larger lower bounds on both bilinear majorants. [Log 41, equation (6)](41_single_seed_signed_prime_sum.md)

## The completed Weil space, dilation group and generator

Let \(\Gamma=\{\gamma\in\mathbb R:\xi(\tfrac12+i\gamma)=0\}\) contain the distinct signed ordinates, and write \(m_\gamma\) for their zero multiplicities. On \(\mathcal D_0=(-\partial_u^2+1/4)C_c^\infty(\mathbb R;\mathbb C)\), take \(\widehat f(t)=\int f(u)e^{-itu}\,du\). The exact mixed explicit formula of Log 39, using the reality just established, gives
\[
 Q(f,h)=\sum_{\gamma\in\Gamma}m_\gamma\widehat f(\gamma)
                         \overline{\widehat h(\gamma)}.
\]
This proves global Weil positivity for both parities and their arbitrary complex combinations. In particular the exact theta kernel of Log 45 has the Gram representation \(L(u,v)=\sum_\gamma m_\gamma b_u(\gamma)\overline{b_v(\gamma)}\) for real \(u,v\), and each fixed-point derivative matrix is positive semidefinite. The map \(Jf=(\widehat f(\gamma))_\gamma\) is an isometry of the quotient by the null space into \(\ell^2(\Gamma,m)\). [Mixed explicit formula](39_global_operator_audit.md) · [Theta kernel identity](45_coupled_theta_form.md)

**Density and the operator core.** Fix \(\gamma_0\in\Gamma\) and \(h\in C_c^\infty\) with \(\int h=1\). For \(L\ge1\) take the pole-free test
\[
 f_{L,\gamma_0}(u)=\frac{(-\partial_u^2+1/4)
           (L^{-1}h(u/L)e^{i\gamma_0u})}{\gamma_0^2+1/4}.
\]
Its transform is \((t^2+1/4)\widehat h(L(t-\gamma_0))/(\gamma_0^2+1/4)\). It equals one at \(\gamma_0\) and tends to zero at every other node. Rapid Fourier decay and \(N(T)=O(T\log(2+T))\) give dominated convergence also with weights \(m_\gamma(1+\gamma^2)\). Hence each coordinate vector is approximated in graph norm. Finite sequences are dense in both weighted spaces by truncation. The completion of the exact Weil quotient is therefore all of \(\ell^2(\Gamma,m)\), and the test images form a core for multiplication by \(\gamma\).

Translation \(T_vf(u)=f(u-v)\) acts there by \((U_va)_\gamma=e^{-iv\gamma}a_\gamma\). This is unitary and strongly continuous by dominated convergence. With \(x=e^u\) the action on test functions is \(x\mapsto e^{-v}x\). Stone's theorem with \(U_v=e^{-ivD}\) gives the global Hilbert-space self-adjoint generator
\[
 (Da)_\gamma=\gamma a_\gamma,\qquad
 \operatorname{Dom}D=\left\{a\in\ell^2(\Gamma,m):
             \sum_\gamma m_\gamma\gamma^2|a_\gamma|^2<\infty\right\},
 \qquad D^*=D.
\]
The difference quotient converges on this domain since \(|e^{-iv\gamma}-1|\le |v\gamma|\). Conversely its coordinatewise limit forces \((\gamma a_\gamma)_\gamma\in\ell^2(\Gamma,m)\). On the test core \(D Jf=J(-i\partial_u f)\), which is \(-ix\partial_x\) in logarithmic pullback coordinates. Thus this is the closure of the geometric infinitesimal dilation on the actual Weil completion.

The set \(\Gamma\) has no finite accumulation point by analyticity of \(\xi\). For \(\lambda\notin\Gamma\) the resolvent multiplies by \((\gamma-\lambda)^{-1}\) and is bounded. Each \(\gamma\in\Gamma\) has the coordinate vector as an eigenvector. Hence \(\sigma(D)=\Gamma\), purely point spectrum. In this scalar realization the eigenspace at each distinct ordinate has dimension one. The mass \(m_\gamma\) weights the squared norm of its coordinate indicator, and for any vector \(a\) its spectral measure has mass \(m_\gamma|a_\gamma|^2\) there.
