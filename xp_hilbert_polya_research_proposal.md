# Arithmetic return maps for the \(xp\) Hamiltonian
## A Hilbert–Pólya research proposal

### Objective

Determine whether a global arithmetic construction can turn the local dilation Hamiltonian \(H=xp\) into a spectral problem with the prime-orbit terms of the Riemann explicit formula. Test four proposed arithmetic mechanisms for return maps and quantization, and a fifth mechanism for the signed orbit weights. Treat the first four as independent hypotheses. A mechanism that explains a fractional spectral offset earns that result even if it leaves the zeta spectrum unexplained.

Starting point. On \(x>0\), \(q=\log(x/x_0)\) and \(P=xp\) are canonical, and \(H=P\) gives \(\dot q=1\). The optional spiral form \(H=rp_r+\omega p_\theta\) also has a conserved angle \(\theta-\omega\log(r/r_0)\). Both give a local clock. An \(\ell\)-fold dilation takes time \(\log\ell\). In the full log-radius line the quantum generator is equivalent to \(-i\hbar\partial_q\), with continuous spectrum. A global return rule, quantum domain, and trace prescription are therefore essential. The optional spiral angle can supply a gluing coordinate. Its inclusion should be justified by an observable effect of the gluing.

### Current status

The eta boundary spectrum and graded cancellation have been derived in local models. The curve comparisons, genus fits, global eta construction, and regulator comparisons remain untested. No global self-adjoint operator has been constructed.

### What must be matched

Use \(p\) for a prime, \(r\geq1\) for a repetition, and set \(\hbar=1\) in the zeta normalization. With \(\widehat h(u)=\int_{\mathbb R}h(t)e^{-iut}\,dt\), take even test functions with smooth compactly supported Fourier transforms. The target is
\[
\begin{aligned}
\sum_\rho h\!\left(\frac{\rho-\tfrac12}{i}\right)
={}&h(i/2)+h(-i/2)\\
&+\frac{1}{2\pi}\int_{\mathbb R}h(t)
 \left[\operatorname{Re}\frac{\Gamma'}{\Gamma}\!\left(\frac14+\frac{it}{2}\right)-\log\pi\right]dt\\
&-\frac1\pi\sum_p\sum_{r\ge1}(\log p)\,p^{-r/2}\,\widehat h(r\log p).
\end{aligned}
\]
Here \(\rho\) runs over all nontrivial zeros with multiplicity. Keep the argument \((\rho-\tfrac12)/i\) complex in the research target. Replacing it by \(\operatorname{Im}\rho\) from the outset would assume the location that a self-adjoint realization is meant to establish. The compact frequency support allows individual prime-power terms to be isolated analytically. A full spectral construction also has to account for the archimedean integral and the pole terms.

Distinguish three observables throughout: the classical return time or rotation number, the quantum holonomy and resulting offset \(\alpha\bmod1\), and the repetition weight in the trace. Write down which observable supplies any claimed denominator. Use the same definitions across comparison cases.

### 1. Ramification and bad reduction

Original claim. The denominator of a global Poincaré return map is \(\prod_{p\mid N}e_p\), where \(e_p\) is a local ramification index of a bad fiber, and split versus non-split multiplicative reduction determines a sign. This predicts different returns for curves sharing a conductor but having different bad fibers. It also proposes a link from Kodaira fibers to the fractions \(1/12\) and \(1/24\).

Test. Fix the family, base, covering or extension defining \(e_p\), section, and return map. Specify the sign observable, including how it transforms under repetition. At each bad prime use Tate's algorithm for the Kodaira type, minimal discriminant valuation, conductor exponent, splitness, and Tamagawa number. Compute the extension ramification index separately. For multiplicative \(I_n\) reduction, \(n=v_p(\Delta_{\min})\). A complex one-parameter degeneration of type \(I_n\) has monodromy conjugate to \(T^n\), with \(T=\begin{psmallmatrix}1&1\\0&1\end{psmallmatrix}\). These offer distinct candidate inputs and must be kept distinct from an extension's ramification index.

Start with curves in the conductor-11 isogeny class, where the conductor and \(L\)-function agree. Compare minimal models with different discriminant valuations. Use an unramified quadratic twist locally to vary splitness while controlling the ramification of the splitting extension. Include a good reduction control. Compute the return denominator from the defined map in a fixed normalization, then compare it with the proposed product. For the sign, compare with the known local root numbers \(-1\) for split and \(+1\) for non-split multiplicative reduction.

Decision. A case with different values for the independently calculated denominator and product falsifies the chosen formulation. A match obtained by defining the return map using that product does not test it. If the dynamics depends only on the elliptic \(L\)-function, curves in an isogeny class must give the same spectral prediction. If it distinguishes elliptic models, specify the extra geometric data and what observable detects it. Keep any elliptic \(L\)-function trace formula separate from the Riemann zeta target.

### 2. Arithmetic genus and Bohr–Sommerfeld phase

Original claim. A determinant-line correction gives a high-energy Bohr–Sommerfeld offset \(\alpha=g_{\mathrm{arith}}/12 \pmod 1\) for phase spaces over arithmetic curves.

Test. Identify the curve or family whose genus is used, its determinant line and connection, and the map pulling that line back to the orbit. State the quantization convention, including the Maslov term, orientation, and any half-form or cusp contribution. The identity \(12\lambda=\kappa_1+\delta\) for unmarked stable curves provides a candidate source of a \(1/12\) coefficient, with \(\delta\) the boundary contribution. Derive a loop holonomy from a specified connection. Curvature or a degree on its own does not determine the holonomy around every loop.

Choose one operator construction uniformly across modular curves, including its domain and cusp treatment. Compare different genera and at least one pair of equal genus with different cusp data. Use the same normalization and a specified action variable \(I(E)=\oint P\,dq\). With the convention \(I(E_n)/(2\pi\hbar)=n+\alpha+o(1)\), subtract independently calculated phases and estimate the remaining offset modulo one. Fit several high-energy windows if numerical spectra are needed. Do not impose linear spacing in \(E\) unless the action is linear.

Decision. An offset that varies within an equal-genus comparison falsifies the genus-only law under the fixed construction. A numerical fit is evidence for that operator and convention. A general result requires deriving the phase and its dependence on genus.

### 3. Eta multiplier and fractional quantization

Original claim. Dedekind eta supplies an order-24 return phase, leading to a \(1/24\) quantization denominator. Eta products at modular level \(N\) may determine denominators through the least common multiple of their relevant multiplier orders.

Exact starting calculation. On the circle \(q\sim q+L\), choose the boundary condition \(\psi(q+L)=e^{2\pi i j/24}\psi(q)\). Solving \(-i\hbar\partial_q\psi=E\psi\) gives
\[
E_n=\frac{2\pi\hbar}{L}\left(n+\frac{j}{24}\right),\qquad n\in\mathbb Z.
\]
The offset is \(j/24\bmod1\), since \(\eta(\tau+1)=e^{2\pi i/24}\eta(\tau)\). This gives \(1/24\) and \(1/12\) for \(j=1,2\). It also distinguishes the offset from the spacing: in this model the action is \(2\pi\hbar(n+j/24)\), rather than a general lattice \(2\pi\hbar n/24\).

Test. Build the quantum line over a specified modular orbifold or cusp model and show that its cusp generator acts by the proposed eta automorphy factor. Handle the half-integral weight or metaplectic lift explicitly. For \(\Gamma_0(N)\), pick cusp loops, compute cusp widths and the automorphy of selected eta products, and calculate the orders of the actual resulting phases. At the cusp at infinity the phase of \(\prod_{d\mid N}\eta(d\tau)^{a_d}\) under \(\tau\mapsto\tau+1\) is \(\exp(2\pi i\sum_d d a_d/24)\). Compare with other cusps using their scaling matrices. Include the untwisted line and \(\eta^{24}\) at the level-one cusp as controls. Compute the order after combining factors, since cancellations can reduce it.

Decision. Derive the spectral offset from a natural quantum line on the proposed geometry. A manually imposed cusp phase establishes the toy result only. Test the least-common-multiple claim for a specified collection of loops and products, with the orbifold and lift conventions fixed.

### 4. Regulator and quantization error

Original claim. The Beilinson regulator of data attached to a trajectory equals the deviation of its action from integer Bohr–Sommerfeld quantization, with vanishing implying exact quantization and nonzero values explaining extra denominators. The proposed CM/non-CM comparison treats CM as a proxy for vanishing. CM alone does not give vanishing, so the measured regulator is the relevant variable.

Test. Choose an explicit spectral curve \(C\subset(\mathbb C^\times)^2\) and an operator independently obtained by quantizing its defining equation. Specify the \(K_2\) symbol \(\{x,y\}\), tame symbols at punctures, homology cycle \(\gamma\), branches, and regulator normalization. First reproduce a known regulator-based quantizability example from the quantum-curve literature. Then compute regulator holonomy and compare it with the phase extracted from an independent spectral or exact WKB calculation. Include a case with trivial or torsion regulator data and a case with a demonstrably nontrivial regulator. Use CM examples only with verified regulator data.

Compare phases in a common group and normalization, with any Maslov and boundary phases accounted for. For instance, compare
\[
\exp\!\left(i I_\gamma/\hbar-i\pi\mu_\gamma/2\right)
\quad\text{with a specified regulator holonomy along }\gamma .
\]
This is a candidate relation. A real absolute-error identity would additionally require a choice of real lift and a consistent rule for \(n\). Test integer denominators only for data that yield a rational quantity with a specified normalization. A transcendental period has no rational denominator to factor.

Decision. Determine whether the regulator controls the existence of a quantization, the leading phase, an exact spectral correction, or some combination. These are distinct outcomes. A counterexample to the phase equality with independently computed sides rejects that equality in the chosen setting.

### 5. Prime periods and graded cancellation of orbit weights

Proposed mechanism. Construct a return flow with local \(xp\) coordinates and primitive periods \(T_p=\log p\). If the transverse return map has a symplectic multiplier pair \(p,p^{-1}\), then at the \(r\)-th repetition the conventional stability factor is
\[
\frac{1}{\sqrt{|\det(1-M_p^r)|}}
 = \frac{p^{-r/2}}{1-p^{-r}}.
\]
A graded return operator with one even multiplier \(p^{-1}\) and one odd multiplier \(1\) has
\[
\operatorname{Str}(U_p^r)=p^{-r}-1.
\]
Multiplying these two local expressions gives exactly \(-p^{-r/2}\); multiplying by \(T_p\) recovers the target prime coefficient. A scalar eta phase cannot give this correction for all repetitions. Its modulus is one and it is raised to the \(r\)-th power.

Local test. Realize the two multipliers geometrically, starting with the pullback of the contraction \(z\mapsto p^{-1}z\). It acts by \(1\) on constants and by \(p^{-1}\) on the span of \(dz\). A parity shift assigns the desired grading. This reproduces the algebra on an invariant pair of vector spaces. To promote it to a trace construction, explain the complex or bundle that selects those spaces, the role of the other modes, and why the trace contains the stability factor exactly once. Check all \(r\) symbolically and use arbitrary finite prime sets to test the resulting distribution against frequency windows isolating \(r\log p\).

Global test. Compare the suspension picture with arithmetic flows attached to \(\operatorname{Spec}\mathbb Z\), including Deninger's construction. Look for a global phase space or cohomological flow that yields the prime-indexed orbits and their weights without inserting the zeta zeros as input. Exclude extra primitive periods or account for their net trace contribution. In particular, test whether concatenated returns create primitive paths of length \(\log(pq)\) for distinct primes and whether the model removes or cancels them. Then derive the archimedean and pole terms with the same test-function normalization.

Spectral test. If the result is a supertrace, identify the graded component or reduction with a positive Hilbert inner product and a self-adjoint generator, and show why its spectral trace is the relevant signed component of the formula. Establish the operator domain and trace or regularization prescription. Matching the prime sum alone is a meaningful intermediate result. A Hilbert–Pólya result requires the full explicit formula and spectral identification, including multiplicities and the exclusion of off-line zeros.

### Execution and deliverables

1. Freeze the observables and conventions. Reproduce the exact eta boundary calculation and graded-weight algebra. Record both as local baselines.
2. Start the arithmetic and geometry checks independently. Produce a conductor-11 comparison table, a modular-curve and cusp comparison, and a worked regulator example. If the corresponding dynamical model has yet to be defined, report the arithmetic data and the precise missing map. The arithmetic data alone cannot adjudicate a claim about returns.
3. Build the smallest admissible local return model and compare its trace with the prime-power distribution. Advance to the global test once there is a candidate geometry or trace theory responsible for the local factors.
4. Deliver a technical report, reproducible code or exact worksheets, and a ledger for all five claims. For every claim record the formulation tested, inputs, normalization, derivation or data, a counterexample if found, and one status: established in the stated scope, falsified in the stated scope, numerically supported, or open with a specific missing construction. Preserve negative results and distinguish model assumptions from predictions.

### References

- Berry and Keating, [The Riemann Zeros and Eigenvalue Asymptotics](https://doi.org/10.1137/S0036144598347497).
- Sierra and Rodríguez-Laguna, [\(H=xp\) Model Revisited and the Riemann Zeros](https://arxiv.org/abs/1102.5356).
- [Guinand–Weil explicit formula with test-function conventions](https://doi.org/10.1007/s00209-021-02820-9).
- Deninger, [Dynamical systems for arithmetic schemes](https://arxiv.org/abs/1807.06400).
- [Sage reference for local elliptic curve data](https://doc-gitlab.sagemath.org/html/en/reference/arithmetic_curves/sage/schemes/elliptic_curves/ell_local_data.html) and [LMFDB elliptic curve data](https://www.lmfdb.org/api/ec_curvedata/).
- [Moduli of curves notes on the Mumford relation](https://sites.math.washington.edu/~jarod/moduli-versions/moduli-9-19-23.pdf) and [Dedekind eta transformation law](https://www.mi.uni-koeln.de/~mmertens/ModularFormsTianjin2018.pdf).
- Gukov and Sułkowski, [A-polynomial, B-model, and quantization](https://doi.org/10.1007/JHEP02%282012%29070).

- Dokchitser, Evans, and Wiersema, [Local root numbers in the multiplicative cases](https://discovery.ucl.ac.uk/id/eprint/10112651/7/Dokchitser_On%20a%20BSD-type%20formula%20for%20L-values%20of%20Artin%20twists%20of%20elliptic%20curves_AOP.pdf).
- Deninger and Wingberg, [On the Beilinson conjectures for elliptic curves with complex multiplication](https://ncatlab.org/nlab/files/DeningerWingberg.pdf).
