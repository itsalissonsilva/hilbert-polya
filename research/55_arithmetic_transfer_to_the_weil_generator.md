# From the arithmetic lift inequalities to the Weil dilation generator

**Verdict.** Alpöge's original **untwisted** prime estimate on sparse intervals suffices for a test-by-test proof of Weil positivity. The two ingredients that transfer the estimate are a signed gamma moment of the prime remainder and the exact identity \(W*k=0\). The latter turns small correlations on long intervals into a vanishing contour integral for each fixed test. Positivity follows on arbitrary finite complex combinations. We complete the prime-side form and apply Stone's theorem before identifying any spectral point. The proof uses the original upstream arithmetic theorem. The transfer below is a mathematical proof, separate from the independently checked Lean developments.

## 1. Which arithmetic results enter

I checked the relevant original declarations, the readable shorter proof at commit 72fead102f663d5c7a407964a13dc0cf9d977207 and the independent verification records. Rubinstein's outlines identify the corresponding stages. I did not rerun either Lean build. [Alpöge's release](https://alpo.ge/remark.pdf) · [Original verification](https://math.mit.edu/~drew/grh/) · [Shortened verification](https://math.mit.edu/~drew/shortgrh/) · [Rubinstein's shorter outline](https://math.uwaterloo.ca/~mrubinst/alpoge_claude_grh/rh-outline.pdf)

**Original proof.** Fix sufficiently small \(\eta>0\). On arbitrarily late intervals \([Z,Z^{3/2}]\), at each sufficiently large \(x\) the construction supplies auxiliary primes \(q,d\), a table with column group of order \(n\), sets \(T_1,T_2\) of columns, lift length \(m\), scale parameter \(k_1\), and weights \(w_{uj}\) on its \(2n\) cells. These data can depend on \(x\). Write \(\chi_d=(\cdot/d)\), \(a_t/b=x+O(1)\). The arithmetic contribution and its centering at translate \(u\), label \(t\), and step \(j\) are
\[
 P_{utj}=\sum_{\substack{p\ {\rm odd}\\p\ne q}}\sum_{h\ge1}
 (1-\chi_d(p^h))\log p\,\bigl(a_t/p^h-w_{uj}(\mathrm{cell}(t,p^h))\bigr)_+ ,
\qquad
 M_{utj}=a_t\left(\log a_t-1-\gamma+\frac{L'}L(1,\chi_d)
           -\frac1{2n}\sum_i\log w_{uj}(i)\right).
\]
For every constructed translate,
\[
 \sum_{t\in T_1,j}(P_{utj}-M_{utj})\le E,\qquad
 E/\mathcal B\le x^{C\eta}\left(x/m+xm/k_1+m+k_1/n^2\right),
 \qquad \mathcal B=|T_1|mb\,|T_2|/(2n).
\]
Here \(C\) is absolute. Inert-prime divisibility bounds the valuations of derivative minors from below. Derivative losses produce the positive parts. Complex norms of chains of theta lifts, lattice slopes, denominator bounds and a rank estimate bound how much divisibility their images can have. Averaging translates and controlling the auxiliary quadratic character contributions removes the table and the twist. The two costs \(x/m\) and \(m\) balance for \(m\) of order \(\sqrt x\). In the conductor-one specialization, for **every** \(\eta>0\) there are arbitrarily large \(Z\) such that
\[
 G(x)=\sum_{n\le x}\Lambda(n)(x/n-1)-x\log x+(1+\gamma)x
       \ \le x^{1/2+\eta}\qquad (Z\le x\le Z^{3/2}).                 \tag{1}
\]
Every prime power is present in (1). In the source the exponent loss before rescaling \(\eta\) is \((e_D+e_L+7)\eta\). The arithmetic input to our proof ends here, before the original pole-detection argument. [Original local divisibility](https://github.com/homeowmorphism/riemann-hypothesis-original/blob/as-published/src/Formalism/SharpRestriction/GrowthBounds/CoarseMultiplicity/KeyMinorDvd.lean#L9-L47) · [Per-translate comparison](https://github.com/homeowmorphism/riemann-hypothesis-original/blob/as-published/src/Development/AutomorphicArithmetic/DedekindLFunctions/LandauTheorems/ChTop.lean#L34-L52) · [Original arithmetic reduction](https://github.com/homeowmorphism/riemann-hypothesis-original/blob/main/src/Development/AutomorphicArithmetic/PrimitiveCosets/CoreGm.lean#L9-L59) · [Window quantifiers](https://github.com/homeowmorphism/riemann-hypothesis-original/blob/as-published/src/Development/AutomorphicArithmetic/CharacterBoxes/WinPairs.lean#L3-L11) · [Zeta specialization and normalization](https://www.math.uwaterloo.ca/~mrubinst/alpoge_claude_grh/zeta-paper_v2.pdf#page=5) · [Table and error terms](https://www.math.uwaterloo.ca/~mrubinst/alpoge_claude_grh/zeta-paper_v2.pdf#page=37)

The original source packages this comparison in its window inequality. Its next declaration takes a separate step to zero exclusion. The original proof supplies the family and arithmetic hypotheses of the window inequality, including the auxiliary character estimates used in removing the twists. Rubinstein's prose exposition quotes some of these geometric inputs. [Window theorem and the subsequent implication](https://github.com/homeowmorphism/riemann-hypothesis-original/blob/main/src/Development/AutomorphicArithmetic/PrimitiveCosets/LevelGmLeOnFamilyScales.lean#L25-L31) · [Concordance for the geometric hypotheses](https://www.math.uwaterloo.ca/~mrubinst/alpoge_claude_grh/zeta-paper_v2.pdf#page=221)

**Shortened proof.** Fix \(q>0\) divisible by \(18480\) and a prime \(d\equiv q/2-1\bmod q\). For every admissible datum let \(D\) be target dimension, \(H_0\) the common main amount, \(L=fa(\log b)^4\), \(I=10\log(1+2b^2)fa(\log b)^3\), with \(f\) the number of infinite places of the datum. Divisibility and the chain of lifts bound individual norms of short integral images. For an independent family of size \((1-4/b^2)D\le n\le D\), its upper covolume and index estimates and the lower lattice estimate give
\[
 D(H_0-3L)\le n(H_0+L-m\,\mathrm{rem})+2DI,\qquad
 m\,\mathrm{rem}\le fa(\log b)^5 .
\]
Put \(\lambda_d(n)=\Lambda(n)\mathbf1_{n\equiv1(q)}(1-\chi_d(n))\) and \(R_{q,d}(y)=\sum_{n\le y}\lambda_d(n)(1/n-1/y)-\log y/\varphi(q)-c_{q,d}\), with the constant making the remainder tend to zero. The next comparison gives
\[
 R_{q,d}(x)\le\varphi(q)(\log b)^6/m+
       |R_{q,d}(x_1)|+\log b\,|R_{1,d}(x_1)|.
\]
The scale choices \(\sqrt x\le m\le2\sqrt x\) and sufficiently large \(x_1\) give \(R_{q,d}(y)\le y^{-1/2+\eta}\) for all sufficiently large real \(y\), for each fixed \(q,d,\eta>0\) as above. The threshold can depend on all three. The separate theorem in *Zeros/Criterion* adds an auxiliary twist selection and pole comparison. Neither that criterion nor a consequence about zeta zeros enters the proof below. [MainInequality](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/MainInequality.lean#L72-L145) · [OneSidedBound, scales](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/OneSidedBound.lean#L28-L88) · [OneSidedBound, conclusion](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/OneSidedBound.lean#L185-L223) · [Downstream criterion](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/Zeros/Criterion.lean#L26-L79)

## 2. Testing the lift on two compact tests

Take \(f_i=D_0 h_i,\ D_0=-\partial^2+1/4,\ h_i\in C_c^\infty(\mathbb R;\mathbb C)\). Both exponential moments of \(f_i\) vanish by integration by parts. With \(C_{ij}=f_i*\widetilde f_j\), \(\widetilde f(t)=\overline{f(-t)}\), and \(\widehat f(\xi)=\int f(t)e^{-i\xi t}dt\), the prime-side matrix is
\[
 Q_{ij}=\int_{\mathbb R}\bigl(\Re\psi(1/4+i\xi/2)-\log\pi\bigr)
   \widehat f_i(\xi)\overline{\widehat f_j(\xi)}\,\frac{d\xi}{2\pi}
 -\sum_{n\ge2}\frac{\Lambda(n)}{\sqrt n}
       [C_{ij}(\log n)+C_{ij}(-\log n)].                              \tag{2}
\]
Its diagonal at \(\sum_i c_i f_i\) contains every \(c_i\bar c_j Q_{ij}\). [Log 39](39_global_operator_audit.md)

The original Bessel identity has a common isometry \(V\), individual isometries \(U_u\) and nonzero scalars \(a_u\), identifying \(B_u(\phi,F)\) with \(a_u\,\mathrm{bes}_u(U_u\phi,VF)\). Its rank argument retains blocks \(B_u^*B_v\) through their squared Hilbert–Schmidt norms. Independent phase changes preserve the extracted trace-square statistic and image covolumes while changing mixed blocks. In the shorter proof there is the exact identity \(P_\vartheta=\Theta_\vartheta^*\Theta_\vartheta=c_\vartheta c_Q^m R_\vartheta\) on complex target forms, where \(R_\vartheta\) is the Rallis Hecke product. It retains mixed inner products. Hadamard's subsequent bound uses individual integral-vector lengths. The two shears \((y_1,y_2)\mapsto(y_1\pm y_2,y_2)\) preserve lattice, index and covolume while the first squared lengths differ by \(4\Re\langle y_1,y_2\rangle\). The sheared vectors need not belong to the selected short list. [Original mixed identity](https://github.com/homeowmorphism/riemann-hypothesis-original/blob/as-published/src/Formalism/SharpRestriction/GlobalTheoremInputs.lean#L58-L61) · [Original mixed-block rank estimate](https://www.math.uwaterloo.ca/~mrubinst/alpoge_claude_grh/zeta-paper_v2.pdf#page=147) · [Shortened mixed identity](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Determinant/Chain/NormOfChain.lean#L184-L200)

Here is a concrete failed encoding. For a target vector \(y\) put \(A=P_\vartheta/(1+\|P_\vartheta\|)\) and send \(f\) to \(\Theta_\vartheta\int f(t)e^{-itA}y\,dt\). Commutation gives mixed Gram entries \(\int\widehat f_i\overline{\widehat f_j}\,d\mu\) for the finite positive spectral measure of \(A\) at \(P_\vartheta^{1/2}y\). All frequencies lie in \([0,1]\). Choose a nonzero real \(g=D_0h\) of support so short that near \(\ell=\log2\) only this prime shift contributes. For \(T_vg(t)=g(t-v)\), (2) gives
\[
 Q(g,T_v g)=A_g(v)-(\log2)/\sqrt2\, C_{gg}(v-\ell).
\]
The archimedean term \(A_g\) is real analytic there by the separated-support digamma kernel \(e^{-t/2}/(1-e^{-2t})\) for \(t>0\). Choose the neighborhood to extend just beyond the support of the translated correlation. The latter vanishes on an open subinterval and equals \(\|g\|_2^2\) at \(\ell\). Hence the full coefficient is not real analytic on this neighborhood. For the proposed encoding, convergence on \(g,g\) bounds the masses \(\int|\widehat g|^2d\mu\), so its entire orbit coefficients are locally uniformly bounded even as rank grows. Their limits would be analytic. Thus this encoding cannot recover the mixed matrix. In the shortened scalar remainder even the coefficient at 2 is invisible to every admissible twist since \(d\equiv7\bmod8\). The untwisting that gives (1) restores it. We use that estimate in the following direct transfer.

The mixed entry at this lag can even be isolated exactly. Choose a real nonzero \(u=D_0h\) supported strictly inside a sufficiently short interval \(I\) and write \(v=D_0b\), \(b\in C_c^\infty(I;\mathbb R)\). As functionals of \(b\), the overlap \(\langle u,v\rangle\) has density \(D_0u\), nonzero and compactly supported strictly inside \(I\). The separated archimedean entry for \(u,T_\ell v\) has a real analytic density on \(I\). Thus the overlap cannot be a multiple of that entry. Choose \(b\) in the latter's kernel with overlap one. Then \(Q(u,T_\ell v)=-\log2/\sqrt2\) exactly, and the diagonals at \(u+T_\ell v\) and \(u-T_\ell v\) differ by \(-4\log2/\sqrt2\).

There is also a sign check on the shortened scalar weight. By character orthogonality, its naturally completed form is the averaged primitive Weil form for characters modulo \(q\) minus the average for their \(d\)-twists, with imprimitive Euler corrections. If \(f_i\) have support in a common interval of length less than \(\log2\), every prime shift and Euler correction vanishes. The pole terms vanish. There are equally many even and odd characters modulo \(q\) and twisting reverses parity, so the averaged gamma terms cancel. Twisting multiplies each primitive conductor by \(d\). The resulting relative mixed matrix is exactly \(-(\log d)[\langle f_i,f_j\rangle_{L^2}]_{ij}\). Its strictly negative diagonal on nonzero tests explains why this relative form cannot serve as the positive Hilbert norm. [Checked conductor and parity identities](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Analytic/QuadraticTwist.lean#L607-L649)

## 3. The one-sided estimate controls all mixed prime correlations

Write \(Y=\log Z\), \(H(t)=e^{-t/2}G(e^t)\) for \(t\ge0\). On \([Y,3Y/2]\), (1) gives \(H(t)\le e^{\eta t}\). Globally \(|H(t)|\ll(1+t)^2e^{t/2}\) from \(\Lambda(n)\le\log n\). The missing lower estimate comes from a signed moment.

For \(\Re s>1\), integration of the ramp gives
\[
 F(s)=\int_0^\infty G(e^t)e^{-st}\,dt
 =-\frac{\zeta'(s)}{s(s-1)\zeta(s)}-\frac1{(s-1)^2}+\frac{1+\gamma}{s-1}.
\]
The Laurent expansion cancels both polar terms at 1. We need one Cauchy disk. Write \(M(y)=\xi(1/2+y)=\int k(u)\cosh(yu)\,du\) for the positive even arithmetic theta kernel. Its positivity follows from its real theta series on \(u\ge0\) and reflection. From \(M(1/2)=1/2,\ M(3/2)=\pi/6\), the identity \(\cosh(3v)-\cosh v=4\sinh^2v\cosh v\), and \(\cosh v-1\le v^2\cosh v/2\), we have
\[
 M''(1/2)\le\pi/6-1/2,\qquad M(0)\ge1/2-M''(1/2)/8.
\]
For \(1/2\le\sigma\le1,\ |\tau|\le6\), evenness and \(\cos v\ge1-v^2/2\) now give \(\Re\xi(\sigma+i\tau)\ge M(0)-18M''(1/2)>0\). The portion of \(|s-32|\le b=63/2\) with \(\Re s\le1\) lies in this rectangle, since \(|\Im s|^2\le b^2-31^2<36\). On \(\Re s>1\) the Euler product applies. Thus \(F\) is holomorphic on a neighborhood of this disk. This check uses the positive theta moments themselves. [Original ramp transform](https://www.math.uwaterloo.ca/~mrubinst/alpoge_claude_grh/zeta-paper_v2.pdf#page=6) · [Theta normalization and positivity](51_prime_side_theta_schur_complement.md)

Let \(j=\lfloor bT\rfloor\) and \(w_T(t)=b^{j+1}t^je^{-bt}/j!\). This is a probability density. Cauchy's estimate gives a bound independent of \(T\),
\[
 \left|\int_0^\infty H(t)w_T(t)\,dt\right|
    =\frac{b^{j+1}}{j!}|F^{(j)}(32)|
    \le b\max_{|s-32|=b}|F(s)| .                                           \tag{3}
\]
For \(6Y/5\le T\le61Y/50\) and an absolute \(c>0\),
\[
 \int_{t\notin[Y,3Y/2]} |H(t)|w_T(t)\,dt=O(e^{-cY}).                      \tag{4}
\]
Indeed, set \(T'=j/b\) and \(h(v)=1-v+v\log v\). Stirling's bound gives \(e^{t/2}w_T(t)\ll T^{-1/2}\exp(t/2-bt h(T'/t))\). At \(t=Y,3Y/2\) we have \(h(T'/t)>1/63\) with a fixed margin for large \(Y\). Use \(h(v)\ge(v-1)^2/(2\max(1,v))\), \(T/Y\ge6/5\), \(T/(3Y/2)\le61/75\). The derivative of the exponent is \(1/2-b+j/t\), positive on the lower tail and bounded above by a negative constant on the upper tail. This absorbs the polynomial factor in \(|H|\) and proves (4).

On the good interval \(H_+\le e^{3\eta Y/2}\). Using \(|H|=2H_+-H\), (3) and (4) give \(\int |H|w_T\le2e^{3\eta Y/2}+O(1)\). On \(|t-T|\le B\), Stirling's formula gives \(w_T(t)\gg_B T^{-1/2}\) for fixed \(B\). Choosing \(\eta\) sufficiently small compared with \(\varepsilon\) proves that, for arbitrarily large \(Y\),
\[
 \int_{T-B}^{T+B}|H(t)|\,dt\ll_{\varepsilon,B}e^{\varepsilon T}
          \quad (6Y/5\le T\le61Y/50).                                      \tag{5}
\]
The intervals can be chosen independently of \(B\), with the threshold allowed to depend on it.

On \(t>0\) the distributional identity for the full prime measure is
\[
 (\partial_t^2-1/4)H=\sum_{n\ge2}\Lambda(n)n^{-1/2}\delta_{\log n}-e^{t/2}\,dt .
\]
Each normalized ramp has derivative jump \(n^{-1/2}\). Against \(C_{ij}(t-T)\), the continuous term integrates to zero by the two pole moments. Consequently, uniformly on the same intervals,
\[
 \begin{aligned}
 P_{ij}(T)&=\sum_{n\ge2}\frac{\Lambda(n)}{\sqrt n}C_{ij}(\log n-T)
    =\int H(t)(C_{ij}''-C_{ij}/4)(t-T)\,dt,\\
 \|[P_{ij}(T)]\|_{\rm op}&\ll_{\varepsilon,\mathcal F}e^{\varepsilon T}       \tag{6}
 \end{aligned}
\]
for every fixed finite family \(\mathcal F\). Apply (5) with a common support bound and the largest derivative sup norm. This is the singular operator norm, since a positive relative lag need not give a Hermitian matrix. Equation (6) retains all complex phases. We only use the interior intervals on which it is proved.

## 4. From those intervals to a sign for a fixed test

Fix a finite family \(\mathcal F\) and any \(f=\sum_i c_i f_i\), with complex coefficients. Let \(C\) be the even part of \(f*\widetilde f\). It is real and retains the full quadratic form since \(W\) is even. Equation (6) applies to both orientations: the reflected kernels are \(C_{ij}(-t)=\overline{C_{ji}(t)}\). Let \(W=A+\check A\) be the real even prime-side distribution, including the pole terms, and \(B=W*C\). The causal distribution \(A\) is supported on \([0,\infty)\). In the convention \(\mathcal L h(z)=\int h(t)e^{-zt}\,dt\), it satisfies
\[
 \mathcal LA(z)=M'(z)/M(z)\quad(\Re z>1/2),\qquad k*W=0 .
\]
These are prime-side identities. The absolutely convergent Euler series gives the prime part of \(\mathcal LA\), the digamma integral supplies its gamma part, and the pole terms supply \(1/(z+1/2)+1/(z-1/2)\). Transforming \(A\) against translates of \(k\) gives opposite functions \(t k(t)\) and \(-t k(t)\) for the two orientations. Hence \(k*B=0\). Also \(B(0)=Q(f,f)\). For large \(t>0\) its prime contribution is \(-\sum_n\Lambda(n)C(\log n-t)/\sqrt n\) and the archimedean part is \(O_f(e^{-t/2})\), by the separated-support kernel. Its pole terms vanish. Thus (6) controls \(|B|\) on the same intervals, and globally \(|B(t)|\ll_f(1+|t|)^2 e^{|t|/2}\) by the trivial prime bound. [Derivation of the causal and theta identities](51_prime_side_theta_schur_complement.md) · [Causal transform for a test](52_even_schur_absorption_and_subthreshold_modes.md)

**Cutting the correlation.** Write \(H_+(u)=\mathbf1_{u\ge0}B(u)\), \(K=k*H_+\), \(E=\mathcal L K\), and \(F_U(z)=\int_0^U B(u)e^{-zu}\,du\). Both \(E\) and \(F_U\) are entire. For \(t<0\) the points in the convolution defining \(K\) are on opposite sides of zero. For \(t>0\) use \(k*B=0\) to write \(K(t)=-\int_{u<0}k(t-u)B(u)\,du\). In both cases \(K\) decays faster than every exponential by the theta tail. For \(\Re z>1/2\), Fubini and the causal formula give
\[
 E=M(D_C+E_0),\qquad D_C(z)=(\mathcal LC)(z)M'(z)/M(z),                  \tag{7}
\]
where \(E_0\) is entire. In fact the difference between \(H_+\) and \(A*C\) has compact support: \(A*C\) vanishes sufficiently far to the left and \(\check A*C\) vanishes sufficiently far to the right. The entire identity \(E=(\mathcal LC)M'+ME_0\) continues to the plane.

The estimate that preserves the sign information is
\[
           M(z)F_U(z)-E(z)\ \longrightarrow\ 0                              \tag{8}
\]
uniformly on any prescribed compact subset of \(\Re z>0\), along cutoffs \(U\) in good intervals. To verify it fix \(\delta\le\Re z\le b_0\), \(\delta>0\), and put \(U=121Y/100\). Choose \(\kappa=1/250\). Then \(|u-U|\le\kappa U\) lies inside \([6Y/5,61Y/50]\). Against \(e^{-zt}\), compare \(k*(B\mathbf1_{[0,U]})\) with \(\mathbf1_{t\le U}K\). Their difference consists of the two crossings \(u\in[0,U],\,t>U\) and \(u>U,\,t\le U\), with opposite signs. The discarded tail of \(K\) tends to zero. In each crossing put \(r=|t-U|,\ s=|u-U|\). The absolute theta factor is \(|k(r+s)|\). For \(s\le\kappa U\), (6) bounds the crossing integral by
\[
 C_{\varepsilon,f} e^{-\delta U+\varepsilon(1+\kappa)U}
     \int_0^\infty\!\int_0^\infty |k(r+s)|e^{b_0r}\,dr\,ds .
\]
For \(s>\kappa U\), use the global growth of \(B\). Up to a factor at most \(O(e^{2U})\) the bound is the tail integral of \(|k(r+s)|e^{b_0r+2s}\), doubly exponentially small in \(\kappa U\). Taking \(\varepsilon<\delta/[2(1+\kappa)]\) proves (8). Each compact set can use its own sequence of arbitrarily large \(Y\). This compares the whole signed correlation with entire functions on the contour of interest.

**The contour sign for arbitrary coefficients.** Fix \(b_0=1\). Bilateral inversion of \(A*C\) at zero and evenness yield \(Q(f,f)=2\int_{(b_0)}D_C(z)dz/(2\pi i)\), oriented upwards. Fix a finite height \(R\) avoiding roots of \(M\) on the horizontal edges. Take any \(0<\delta<1\) avoiding roots on the vertical sides \(\Re z=\pm\delta\) up to that height. On the boundary of \([\delta,1]+i[-R,R]\), \(M\) is bounded away from zero. Equations (7)–(8) approximate \(D_C+E_0\) uniformly there by entire functions \(F_U\). Its boundary integral is zero. Oddness of \(D_C\) gives the same assertion on the reflected left rectangle. Thus the full rectangle's integral \(I_R(f)=\oint D_C(z)\,dz/(2\pi i)\) equals the integral around the central strip. This cancellation concerns an aggregate for the given test.

The following lower estimate does not require determining which roots occur in that strip. Put \(J=\mathcal LC\). Then \(J(i\xi)=(|\widehat f(\xi)|^2+|\widehat f(-\xi)|^2)/2\ge0\) and \(J'(i\xi)\) is purely imaginary. For \(|x|\le1\), Taylor's formula shows
\[
 \Re J(x+i\xi)\ge -K_{\mathcal F}\|c\|_2^2 x^2 .
\]
Indeed \(\sup_{|\Re z|\le1}|J''(z)|\le\int t^2e^{|t|}|C(t)|\,dt\), bounded by a family constant times \(\|c\|_2^2\). The residue of \(JM'/M\) at any root is its positive integer order times \(J\) there. Let \(N_R\) count roots with orders in the entire fixed rectangle. Conjugation makes \(I_R(f)\) real. The residue theorem on the central strip gives the **finite-family inequality**
\[
           I_R(f)\ \ge\ -K_{\mathcal F}\,\|c\|_2^2\,N_R\,\delta^2 .         \tag{9}
\]
The left side is independent of \(\delta\). At fixed \(R\), arbitrarily small admissible \(\delta\)'s exist by discreteness. Therefore \(I_R(f)\ge0\) for every coefficient vector. The cutoff sequence used in (8) may depend on \(R,\delta\). No exchange of that limit with the limit of the heights is needed.

For completeness, the theta tail gives \(\log\max_{|z|\le r}|M(z)|=O(r\log(2+r))\), hence \(O(r\log(2+r))\) roots in that disk by Jensen. For each large integer \(n\), choose \(R\in[n,n+1]\) at distance at least \(n^{-3}\) from the imaginary parts of the roots of modulus at most \(2(n+b_0+2)\). Conjugation handles \(-R\). On the horizontal edges the genus-one logarithmic derivative is polynomially bounded: the nearby denominators cost at most \(n^3\) each and the distant paired subtraction costs \(O(n\sum_{|\rho|>2(n+b_0+2)}|\rho|^{-2})\), here \(\rho\) indexes roots of \(M\) with multiplicity. The rapid vertical decay of \(\mathcal LC\) removes the two edges. On \(\Re z=b_0\) the Euler and digamma estimates give absolute convergence. Oddness then identifies the limiting rectangle integral with \(Q(f,f)\). The finite-height integrals are nonnegative, so \(Q(f,f)\ge0\).

In particular \([Q(f_i,f_j)]\) is positive semidefinite for every finite family. A fixed negative direction would persist on the approximating height contours by convergence and contradict (9). Polarization and entrywise convergence give matrix norm convergence on every fixed finite span.

## 5. Constructing the operator from the prime form

Let \(\mathcal D_0=D_0 C_c^\infty(\mathbb R;\mathbb C)\), \(\mathcal N=\{f\in\mathcal D_0:Q(f,f)=0\}\), and complete \(\mathcal D_0/\mathcal N\) in (2) to obtain \(\mathcal H_W\). Positivity gives Cauchy–Schwarz, so the quotient inner product is well defined. Translation invariance in (2) makes \(U_v[f]=[T_vf]\) unitary with inverse \(U_{-v}\). For \(v\to0\), \(T_vf-f\to0\) in the smooth test topology on a fixed compact set. In that set (2) has finitely many prime shifts and the Fourier integral is continuous by rapid decay, so \(U_v\to I\) strongly on the dense tests, hence on the completion.

Stone's theorem gives a self-adjoint \(D\) on \(\mathcal H_W\), with \(U_v=e^{-ivD}\) and the intrinsic domain
\[
 \operatorname{Dom}D=\{a\in\mathcal H_W:\lim_{v\to0}(U_va-a)/v
                              \text{ exists in }\mathcal H_W\},\qquad
 Da=i\lim_{v\to0}(U_va-a)/v .
\]
On test classes, \(D[f]=[-i f']\) by differentiation in the same compact test topology. In the coordinate \(x=e^u\) with Haar measure \(dx/x\), \(U_v\) sends the argument to \(e^{-v}x\) and the differential expression is \(-ix\partial_x\). This defines the operator without any zero set in its space, domain or action.

## 6. Identifying the spectrum after self-adjointness

Write \(z_\rho=(\rho-1/2)/i\) for each distinct nontrivial zero, \(m_\rho\) for its order, and \(F_f=\widehat f\). Unitarity gives \(|Q(T_vf,f)|\le Q(f,f)\). Its unilateral Laplace transform is therefore holomorphic for \(\Re s>0\). On \(\Re s>1/2\) the mixed explicit formula gives that transform as
\[
 \sum_{\rho}\frac{m_\rho F_f(z_\rho)\overline{F_f(\bar z_\rho)}}{s+i z_\rho}.
\]
Repeated integration by parts gives rapid decay of \(F_f\) on the full bounded strip of node heights. The zero-count bound above gives locally normal convergence away from the indicated poles. If \(\Im z_\rho>0\), choose \(f=D_0h\) for a real unit-integral bump \(h\) sufficiently concentrated near zero. Its transform at both \(z_\rho\) and \(\bar z_\rho\) is nonzero because \(\widehat h\) approaches one at each and the factor \(z^2+1/4\) vanishes only at the two pole parameters. Thus \(-iz_\rho\) would be a genuine pole in \(\Re s>0\), a contradiction. Functional-equation symmetry handles \(\Im z_\rho<0\). This detects every hypothetical off-axis zero using a test from the already constructed space. [Mixed explicit formula and translation detection](39_global_operator_audit.md)

Let \(\Gamma=\{\gamma\in\mathbb R:\xi(1/2+i\gamma)=0\}\) be the distinct signed ordinates and \(m_\gamma\) their orders. The explicit formula and polarization now identify \([f]\mapsto(\widehat f(\gamma))_{\gamma\in\Gamma}\) isometrically with a subspace of \(\ell^2(\Gamma,m)\). For each \(\gamma_0\), take a smooth compact \(h\) of integral one and the tests
\[
 f_{L,\gamma_0}(u)=
 \frac{D_0[L^{-1}h(u/L)e^{i\gamma_0u}]}{\gamma_0^2+1/4},\qquad L\ge1.
\]
Their transforms are \((\xi^2+1/4)\widehat h(L(\xi-\gamma_0))/(\gamma_0^2+1/4)\) at real frequency \(\xi\). They converge to the coordinate indicator on \(\Gamma\), also in the norm with weights \(m_\gamma(1+\gamma^2)\), by rapid decay and the zero count. Finite sequences are dense in both weighted spaces. This proves surjectivity on completion, detection of every actual ordinate, and graph-norm density of the compact test classes. In these coordinates,
\[
 (Da)_\gamma=\gamma a_\gamma,\qquad
 \operatorname{Dom}D=\left\{a\in\ell^2(\Gamma,m):
                      \sum_\gamma m_\gamma\gamma^2|a_\gamma|^2<\infty\right\}.
\]
Indeed \(U_v\) acts by \(e^{-iv\gamma}\) and the difference quotient converges exactly on this domain, by dominated convergence in one direction and coordinatewise convergence in the other. Since \(\Gamma\) has no finite accumulation point, the resolvent off it is bounded multiplication by \((\gamma-z)^{-1}\). Each ordinate has its coordinate eigenvector. Thus \(\sigma(D)=\Gamma\), purely point. In this scalar completion each distinct ordinate has a one-dimensional eigenspace. Its order \(m_\gamma\) is a spectral weight, with mass \(m_\gamma|a_\gamma|^2\) in the spectral measure of a vector \(a\).
