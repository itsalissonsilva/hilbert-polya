# Log 64. Alpöge’s determinants and twisted interval energies

**Follow-up.** [Log 65](65_prime_windows_and_all_twisted_indicator_energies.md) proves the common-sequence estimate from the sparse prime windows and the exact arithmetic theta identity for every interval length. The oscillation result below continues to describe the difference of two energies.

**Verdict.** The original source contains a Gram determinant on a CM determinant line and mixed Gram blocks for automorphic maps. I found no identity giving the mixed prime-side Weil form from either construction. The announcement’s indicator determinant has no identified counterpart on the published proof chain. There is a quantitative obstruction to one way of extending its proposed sign. For the actual zeta Weil form, twisting an interval indicator by the same small fixed frequency raises its energy at some arbitrarily large lengths and lowers it at others. The proof below uses no zero-exclusion theorem.

## 1. What the original sources say

Item 4 of Alpöge’s timeline records $W(1_S)\ge 0$ and attributes it to a determinant. It gives neither the matrix entries nor the class of sets $S$ or the convention for $W$. Item 6 records a special combination of two nested indicators. Item 7 concerns Gan–Gross–Prasad periods and interlacing weights. Item 5 records the switch to a linear estimate for the von Mangoldt ramp. The timeline describes the discovery process. Its numbering does not assert that the released proof deduces the ramp estimate from item 4. Manvir Jaswal independently traced the declarations backwards from `Main.lean` and also reports that he did not find a counterpart to item 4 on that chain. [Alpöge, pp. 3–4](https://alpo.ge/remark.pdf#page=3) · [Jaswal, pp. 2 and 47–49](https://manvirjaswal.github.io/papers/rh-dirichlet-after-alpoge/jaswal-rh-dirichlet-after-alpoge.pdf#page=47)

The following statements are from the original release at commit `40e56bab026552e089d7afcfeff08d2defb9c005`. The distinctions concern their mathematical types. A case-insensitive scan of the complete local source archive found no literal occurrence of `Stepanov` or `Guinand`. A name search cannot exclude a differently named argument. The declarations below provide the substantive check.

- **A genuine Gram determinant.** Under the stated metric and compatibility hypotheses on a polarized CM abelian variety, `topLieVector_norm_sq_eq_gramDet` proves that the squared norm of its top Lie vector at an archimedean embedding is the real part of a Hermitian Gram determinant on the coordinate basis. This measures a volume. Its inputs include the Hermitian metric on the Lie space. Applying it to the zeta Weil form would require a map from logarithmic test functions into such spaces and an identity for their pairings. [Original determinant-line theorem](https://github.com/homeowmorphism/riemann-hypothesis-original/blob/40e56bab026552e089d7afcfeff08d2defb9c005/src/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/TopLieVectorNormSqEqGramDetStatement.lean#L11-L12)
- **An arithmetic minor.** The theorem `key_minor_dvd` proves divisibility of an alternating expression by $w$ when $w^2=p$. Both real signs occur under its actual hypotheses. Take the ring $\mathbb Z[\sqrt 2]$, $p=2$, $w=\sqrt2$, $k=c=1$, $M=N'=I_2$, $u=(1,0)$ and $u'=(1,\pm\sqrt2)$. The Frobenius congruences hold for every $e\ge0$, the required noninitial coordinates are divisible by $w$, and the displayed minor equals $\pm\sqrt2$. In either case it has precisely one factor of $w$. Thus even sharp divisibility here leaves its real sign undetermined. [Original minor and hypotheses](https://github.com/homeowmorphism/riemann-hypothesis-original/blob/40e56bab026552e089d7afcfeff08d2defb9c005/src/Formalism/SharpRestriction/GrowthBounds/CoarseMultiplicity/KeyMinorDvd.lean#L132-L138)
- **Mixed automorphic blocks.** For nonnegative weights the maps $B_u$ have Gram blocks $\sqrt{g_u g_v}\,B_u^*B_v$. The off-diagonal bound packaged in `InputS` controls squared Hilbert–Schmidt norms. Replacing one $B_v$ by $-B_v$ preserves those bounds, the diagonal blocks and $\sum_u g_u B_u B_u^*$, and reverses the corresponding off-diagonal blocks. This is an invariance of the extracted estimates. The separate `BesselId` proposition specifies identifications up to nonzero complex scalars on the individual periods. I found no formula assigning a test $f$ to an automorphic vector and fixing its mixed inner products as $W(f*\widetilde g)$. The subsequent translate comparison `ch_top` bounds a scalar gap. [Gram blocks and trace bounds](https://github.com/homeowmorphism/riemann-hypothesis-original/blob/40e56bab026552e089d7afcfeff08d2defb9c005/src/Formalism/SizeWindowBrackets/TraceSquareAndDiagBounds.lean#L19-L42) · [Bessel identification](https://github.com/homeowmorphism/riemann-hypothesis-original/blob/40e56bab026552e089d7afcfeff08d2defb9c005/src/Formalism/SharpRestriction/GlobalTheoremInputs.lean#L65-L68) · [Scalar comparison](https://github.com/homeowmorphism/riemann-hypothesis-original/blob/40e56bab026552e089d7afcfeff08d2defb9c005/src/Development/AutomorphicArithmetic/DedekindLFunctions/LandauTheorems/ChTop.lean#L37-L52)

## 2. What an indicator estimate could give

Write $W$ for the **full** centered additive zeta Weil distribution, including both pole terms, and $Q(f,g)=W(f*\widetilde g)$ with $\widetilde g(u)=\overline{g(-u)}$. The convention matters. On a small interval about $+\log 2$, the linear functional on the indicator tends to $-\log 2/\sqrt2$ as its length tends to zero. The continuous pole and gamma densities contribute $O(|S|)$ there. A blanket linear sign on all such sets is therefore impossible. A quadratic interval test instead gives the triangle below. Ordinary interval indicators have nonzero pole moments, so the pole terms must be retained when computing their energies. [Prime-side formula, equation (1.2)](https://arxiv.org/html/2611.33001v1#S1)

For $L>0$ set $b_L(u)=(1-|u|/L)_+$ and

$$
A_L(\omega)=W\!\left(b_L(u)e^{i\omega u}\right)
 =L^{-1}Q\!\left(e^{i\omega u}1_{[0,L]},e^{i\omega u}1_{[0,L]}\right).
$$

At zero frequency, $L A_L(0)=2\Psi(L)$ in Suzuki’s convention. This follows, for instance, by comparing the Laplace transform $2h(s)/s^2$ with Suzuki’s Theorem 1.1, where $h(s)=(\xi'/\xi)(1/2+s)$. Suzuki’s Theorem 1.7 proves that $\Psi(L)\ge0$ for all $L>0$ is equivalent to RH. Thus even a scalar determinant for this precise family at **every** length would have a strong consequence for zeta. The missing historical definition prevents identifying item 4 with that theorem. [Suzuki, Theorems 1.1 and 1.7](https://doi.org/10.1112/jlms.12785)

There is a direct transfer that would retain arbitrary complex coefficients. Let $f\in C_c^\infty(\mathbb R;\mathbb C)$, $C_f=f*\widetilde f$, and $\widehat f(\omega)=\int f(u)e^{-i\omega u}\,du$. For $L$ larger than the diameter of the support of $f$, Fourier inversion gives exactly

$$
\int_{\mathbb R} A_L(\omega)|\widehat f(\omega)|^2\,\frac{d\omega}{2\pi}
 = W(b_L C_f)
 = Q(f,f)-\frac{1}{L}W(|u|C_f(u)).                                      \tag{1}
$$

The prime sum on the support of $C_f$ is finite. The gamma kernel grows as $1/(2|u|)$ at the origin, so the last pairing is an ordinary convergent integral there. Fourier inversion under the regularized gamma integral is justified by the rapid decay of $\widehat f$ and the Lipschitz bound on the triangle. Applying (1) to $f=\sum c_j f_j$ retains every $c_j\overline{c_k}$. If $A_{L_j}(\omega)\ge0$ for every real $\omega$ on one common sequence $L_j\to\infty$, (1) realizes $Q$ as the limit of the squared norms of $\widehat f$ in $L^2(A_{L_j}(\omega)\,d\omega/(2\pi))$. This would supply the positivity input for the repository’s operator theorem. [Operator theorem](../Lean/HilbertPolya/PrimeDilationFromWindows.lean#L44)

## 3. A fixed twist crosses the untwisted energy at arbitrarily large lengths

One possible bootstrap for (1) would use the untwisted indicator as a lower bound for the twisted energies. For the true prime and gamma terms this comparison fails even if the twist is fixed in advance and one discards any bounded range of lengths.

**Proposition.** Fix a nonzero critical-line ordinate $\gamma$ of multiplicity $m$. There exists $\omega_0>0$ such that for every fixed $0<|\omega|<\omega_0$, putting

$$
B_\omega(L)=L\big(A_L(\omega)-A_L(0)\big),
\qquad d(\omega)=2\Re h'(i\omega)-2h'(0),
$$

one has

$$
\limsup_{L\to\infty} B_\omega(L)\ \ge\ d(\omega)+\frac{2m}{\gamma^2},
\qquad
\liminf_{L\to\infty} B_\omega(L)\ \le\ d(\omega)-\frac{2m}{\gamma^2}.      \tag{2}
$$

Here $d(\omega)=O(\omega^2)$, so the two bounds have opposite signs for sufficiently small $\omega$. For the existence of a $\gamma$ one can use Hardy’s theorem. The argument places no hypothesis on any other zero. [Hardy, original note](https://fr.wikisource.org/wiki/Page:Comptes_rendus_hebdomadaires_des_s%C3%A9ances_de_l%E2%80%99Acad%C3%A9mie_des_sciences,_tome_158,_1914.djvu/1014)

**Proof.** On $u>0$ the off-diagonal part of the full Weil distribution is

$$
d\nu(u)=\left(2\cosh(u/2)-\frac{e^{-u/2}}{1-e^{-2u}}\right)du
 -\sum_{n\ge2}\frac{\Lambda(n)}{\sqrt n}\,\delta_{\log n}(du).
$$

The subtraction in $B_\omega$ cancels the contact term at zero. Evenness gives

$$
B_\omega(L)=2\int_{(0,L]}(L-u)(\cos(\omega u)-1)\,d\nu(u).
$$

Consequently its Laplace transform for $\Re s>1/2$ is

$$
F_\omega(s)=
\frac{h(s+i\omega)+h(s-i\omega)-2h(s)}{s^2}.                               \tag{3}
$$

Indeed, integrating $(L-u)_+$ in $L$ gives $e^{-su}/s^2$. In the completed logarithmic derivative the two rational pole terms give $2\cosh(u/2)$, the digamma integral gives $-e^{-u/2}/(1-e^{-2u})$, and the absolutely convergent Euler series gives the atoms displayed above. The factor $\cos(\omega u)-1$ makes the gamma integral absolutely convergent at zero. This also derives (3) without any use of a zero expansion.

The function $\xi(1/2+s)$ is nonzero on the nonnegative real axis. This follows from the alternating zeta series on $(0,1)$, the removable values of $\xi$ and the Euler product to the right of $1$. By compactness near $[1/2,1]$ in the zeta variable and the Euler product elsewhere, the shifted logarithmic derivatives in (3) have no positive-real poles for all sufficiently small real $\omega$. Choose $\omega_0$ small enough also to isolate the chosen zero from $i\gamma\pm i\omega$ in the $s$-plane. By the functional equation $h$ is odd, and it is holomorphic at zero. Thus $F_\omega$ has at most a simple pole at zero with residue $d(\omega)=O(\omega^2)$. At $i\gamma$ only $-2h(s)$ contributes a pole. Division by $(i\gamma)^2$ gives the positive residue $r=2m/\gamma^2$.

Suppose $B_\omega(L)\le b$ eventually. The transform of $b-B_\omega$ on its nonnegative tail differs from $b/s-F_\omega(s)$ by an entire function coming from a bounded interval. Landau’s singularity theorem implies convergence throughout $\Re s>0$. Indeed, a finite positive abscissa of convergence would have to be a singularity on the positive real axis, where (3) is regular. For $\delta>0$, the modulus of the tail transform at $\delta+i\gamma$ is at most its value at $\delta$. Multiply by $\delta$ and take $\delta\downarrow0$. The entire correction vanishes after rescaling, giving $r\le b-d(\omega)$. Applying the same argument to an eventual lower bound $B_\omega(L)\ge b$ gives $r\le d(\omega)-b$. These two statements give (2).

This is an oscillation of the **difference**. Both energies can be positive through each crossing. A specially selected sequence of lengths can also avoid one side of the crossings. Thus (2) refutes the eventual untwisted-minimum argument and leaves the common-sequence criterion in (1) available.

## 4. A check from the prime side alone

One can see the same loss of monotonicity at explicit lengths without using any fact about zeros. Differentiating the off-diagonal formula twice in the frequency gives

$$
A_L''(0)=2\int_0^L u^2 b_L(u)
\left(\frac{e^{-u/2}}{1-e^{-2u}}-2\cosh(u/2)\right)du
+2\sum_{\log n\le L}\frac{\Lambda(n)}{\sqrt n}(\log n)^2 b_L(\log n).
$$

For $2/3<L\le\log 2$ the sum is zero, including at the endpoint. On this interval of integration the bracket is

$$
e^{u/2}\left(\frac{1}{2\sinh u}-1-e^{-u}\right)
\le e^{1/6}\left(\frac{1}{2u}-\frac32\right).
$$

Indeed $\sinh u\ge u$, $e^{-u}\ge1/2$, and the last parenthesis changes sign at $u=1/3$, where $e^{u/2}=e^{1/6}$. Integrating the upper bound gives

$$
A_L''(0)\le \frac{e^{1/6}}{12}L^2(2-3L)<0 .
$$

At these lengths zero frequency is a strict local maximum. Continuity in $L$ extends strict negativity a little beyond $\log 2$, where the first prime atom contributes with its actual weight.

**Consequence for the operator.** The published determinants have concrete arithmetic and geometric meanings. To obtain an independent dilation generator from them still requires an arithmetic identification of the mixed Weil pairings, or sufficient control of the twisted energies in (1). The source inspection and the oscillation theorem supply neither sign. The repository already constructs the generator from `SparsePrimeWindows` or from global Weil positivity. This log supplies a proof of the obstruction to the proposed shortcut. Its analytic results have not been formalized in Lean. [Existing Lean theorems](../Lean/HilbertPolya/PrimeDilationFromWindows.lean)
