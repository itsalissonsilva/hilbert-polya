# A prime-side Hilbert–Pólya operator in Lean

## Problem statement

Can the primes be used to construct a self-adjoint dilation operator *D* whose spectrum recovers **every nontrivial zero** of the Riemann zeta function? The Hilbert–Pólya approach seeks the following equality of sets.

```math
\lbrace \rho \mid \rho \text{ is a nontrivial zero of } \zeta \rbrace
= \lbrace \tfrac{1}{2} + i\gamma \mid \gamma \in \sigma(D) \rbrace .
```

**Checked result.** The proof uses the untwisted sparse-window prime estimate from Alpöge’s work. Lean verifies the construction and spectral identification of the prime-side dilation operator from that estimate. Given the prime estimate `SparsePrimeWindows`, Lean constructs *D* from the Weil form, proves self-adjointness, and identifies its spectrum as above. A self-adjoint operator has real spectrum, so the identity places every nontrivial zero on the line with real part ½. An unconditional proof along this route still requires a checked proof of the prime estimate. [Operator theorem](Lean/HilbertPolya/PrimeDilationFromWindows.lean#L68) · [Printed theorem and axioms](Lean/verification/aggregate-operator-audit.txt#L74)

Lean 4.35.0 checked Log 55’s order of proof. The theta cutoff and shrinking-strip inequality give nonnegative contour totals at each good height. Their limit gives Weil positivity. The proof then constructs the generator and uses the dilation group’s correlation bound to identify its spectrum. [Lean proof](Lean/HilbertPolya/PrimeDilationFromWindows.lean#L24) · [Build output](Lean/verification/aggregate-operator-build.txt) · [Dependency and axiom audit](Lean/verification/aggregate-operator-audit.txt)

## From prime windows to the dilation spectrum

The classical Hamiltonian **$H(x,p)=xp$** generates dilations. Hamilton’s equations give $\dot x=x$ and $\dot p=-p$, so its flow is $(x,p)\mapsto(e^t x,e^{-t}p)$. On the positive half-line, take units with $\hbar=1$ and write $p=-i\,d/dx$. Symmetric ordering gives the following differential expression on smooth compactly supported functions.

```math
H_{\mathrm{sym}}\psi
=\tfrac{1}{2}(xp+px)\psi
=-i\left(x\,\frac{d\psi}{dx}+\tfrac{1}{2}\psi\right).
```

In the logarithmic coordinate $u=\log x$, set $f(u)=(W\psi)(u)=e^{u/2}\psi(e^u)$. The half-density factor $e^{u/2}$ converts the position measure $dx$ to $du$ in the squared norm. It also absorbs the $1/2$ in the generator.

```math
(W H_{\mathrm{sym}}\psi)(u)=-i f'(u),\qquad
(V_t\psi)(x)=e^{-t/2}\psi(e^{-t}x),\qquad
(W V_t\psi)(u)=f(u-t).
```

Lean starts in this log coordinate with the translations $T_t f(u)=f(u-t)$. The arithmetic enters through the **Hilbert space** on which those translations act. The prime-side Weil form $Q$ supplies the norm on test vectors. The steps below explain why the prime estimate gives that space a self-adjoint generator and how its spectrum recovers the zeros. [Test space and translations](Lean/HilbertPolya/Weil.lean#L19) · [Generator on tests](Lean/HilbertPolya/Identification.lean#L106)

### 1. Supply the windows

Let $\Lambda$ be the von Mangoldt function and $\gamma_E$ Euler’s constant. The weighted prime-power remainder is

```math
R(x)=\sum_{1\le n\le\lfloor x\rfloor}\Lambda(n)\left(\frac{x}{n}-1\right)
-x\log x+(1+\gamma_E)x.
```

At conductor one, the arithmetic remainder in the upstream comparison is exactly $R(x)$. Given the required families for the trivial character, the comparison yields the following estimate, `SparsePrimeWindows`. For each $\eta>0$ and each real threshold *Y*, there is a $Z\ge\max(Y,1)$ such that

```math
R(x)\le x^{1/2+\eta}\qquad\text{for every }x\in[Z,Z^{3/2}].
```

The same *Z* works throughout the interval. It may depend on both $\eta$ and *Y*. [Lean definition](Lean/HilbertPolya/PrimeWindow.lean#L17) · [Conductor-one identification](Lean/upstream/OriginalPrimeDilation.lean#L18) · [Checked comparison](Lean/verification/native-bridge.txt)

### 2. Control translated tests

The Weil form couples a complex test *f* to copies of itself shifted by the logarithms of prime powers. Write $C_f(v)=\int f(u)\overline{f(u-v)}\,du$ for its autocorrelation and $Q_\infty(f,f)$ for the archimedean gamma integral. The diagonal form is

```math
Q(f,f)=Q_\infty(f,f)
-\sum_{n\ge 2}\frac{\Lambda(n)}{\sqrt n}
\bigl(C_f(\log n)+C_f(-\log n)\bigr).
```

Put $r(u)=e^{-u/2}R(e^u)$. Signed moment estimates convert the one-sided bound on *R* into control of the local integral of $|r|$. A prime-power identity then bounds the translated Weil correlation. For every $\varepsilon>0$ there are a constant *C* and a sequence $U_n\to\infty$ such that

```math
B_f(u)=\mathrm{Re}\,Q(T_u f,f),\qquad
|B_f(u)|\le C e^{\varepsilon u}
\quad\text{for}\quad
\tfrac{120}{121}U_n\le u\le\tfrac{122}{121}U_n.
```

Applying this to a finite complex combination of tests retains its cross terms. [Prime-side form](Lean/HilbertPolya/Weil.lean#L66) · [Local integral bound](Lean/HilbertPolya/LocalRampMass.lean#L81) · [Correlation estimate](Lean/HilbertPolya/PrimeWindowTransfer.lean#L20)

### 3. Obtain the sign of the Weil form

Write $X(z)=\xi(1/2+z)$ and let $J_f$ be the Laplace transform of the symmetrized autocorrelation of $f$. On each closed strip $0<\delta\le\Re z\le1$, the theta identity and the prime windows supply finite cutoffs $F_{f,T}(z)=\int_0^T e^{-zu}B_f(u)\,du$ with

```math
X(z)F_{f,T_n}(z)\longrightarrow J_f(z)X'(z)+X(z)E_f(z).
```

Here $E_f$ is entire. Fix an admissible height $R$ and let $I_R(f)$ be the real part of the normalized contour integral of $J_f X'/X$ around $[-1,1]+i[-R,R]$. The cutoff makes the total integral around each exterior rectangle zero. Throughout the central strip $\Re J_f(w)\ge -K_f\delta^2$. Summing with multiplicity gives

```math
I_R(f)\ge -K_f N_R\delta^2,\qquad
I_R(f)\ge 0,\qquad
\lim_{j\to\infty}I_{R_j}(f)=\mathrm{Re}\,Q(f,f).
```

Here $N_R$ counts all roots in the full rectangle with multiplicity. The middle inequality follows by shrinking $\delta$ **at fixed $R$**. The last equality follows by letting the good heights $R_j$ tend to infinity. Both statements apply to every finite complex combination of tests. The same cutoff also supports a separate proof of zero exclusion using a detecting test. In this construction the detecting test enters during the spectral identification below. [Exterior cancellation](Lean/HilbertPolya/AggregateCutoff.lean) · [Shrinking-strip bound](Lean/HilbertPolya/AggregateStrip.lean) · [Contour limit](Lean/HilbertPolya/WeilContour.lean) · [Log 57](research/57_independent_audit_of_log55.md)

### 4. Construct the prime-side dilation generator

Give each test $f$ the squared seminorm $\mathrm{Re}\,Q(f,f)$. Quotient by the tests of zero seminorm and complete to obtain the Weil Hilbert space. Translation invariance gives $U_t[f]=[T_t f]$, a unitary group on the completion. Continuity on the dense tests gives strong continuity on the whole space. Stone’s theorem defines the self-adjoint generator $D$ by the strong derivative of this group. Its action on smooth test classes realizes the symmetric quantization of $xp$ in log coordinates.

```math
\left.\frac{d}{dt}U_t v\right|_{t=0}=-iDv
\quad (v\in\mathrm{Dom}(D)),\qquad
D[f]=[-i f'] .
```

The prime-side form and translations determine the norm, the group and the generator before the Fourier coordinates are introduced. [Prime-side completion and unitary group](Lean/HilbertPolya/WeilDilation.lean#L46) · [Strong generator](Lean/HilbertPolya/WeilDilation.lean#L101) · [Self-adjointness from positivity](Lean/HilbertPolya/PrimeOperator.lean#L12) · [Action on tests](Lean/HilbertPolya/Identification.lean#L106)

### 5. Bound the correlation of the constructed group

The same $B_f(t)$ that was controlled on sparse windows is now the real part of a matrix coefficient of $U_t$. Cauchy–Schwarz and unitarity give a bound for every real $t$, including when $[f]=0$.

```math
|B_f(t)|=\bigl|\mathrm{Re}\,\langle U_t[f],[f]\rangle\bigr|
\le \|U_t[f]\|\,\|[f]\|=\|[f]\|^2=\mathrm{Re}\,Q(f,f).
```

In particular the one-sided Laplace integral of $B_f$ converges absolutely for $\mathrm{Re}\,z>0$. The global bound supplies every correlation window required by the cutoff theorem. Applying that theorem with the same theta identity gives the transfer used to identify the spectrum of this group. [Orbit bound](Lean/HilbertPolya/WeilDilation.lean#L68) · [Correlation windows from a bounded orbit](Lean/HilbertPolya/ArithmeticCutoff.lean#L64) · [Bounded correlation to cutoff transfer](Lean/HilbertPolya/WindowCutoff.lean#L14)

### 6. Identify the full spectrum and maximal domain

Let $\Gamma$ be the set of distinct signed critical-line ordinates and $m_\gamma$ the order of the corresponding zero. Pairing opposite ordinates in the explicit formula gives Parseval’s identity below. Thus the sample map $S$ is an isometry on test classes.

```math
\|[f]\|^2=\sum_{\gamma\in\Gamma}m_\gamma\,|\widehat f(\gamma)|^2,
\qquad (S[f])_\gamma=\sqrt{m_\gamma}\,\widehat f(\gamma).
```

The range is invariant under every dilation phase, and each ordinate has a test with a nonzero sample there. Averaging those phases isolates the individual coordinate vectors in the closure of the range. The sample map therefore extends to a unitary map onto $\ell^2(\Gamma)$. In these coordinates the entire group and the maximal generator graph are

```math
(SU_t v)_\gamma=e^{-it\gamma}(Sv)_\gamma,\qquad
(SDv)_\gamma=\gamma(Sv)_\gamma,\qquad
S\,\mathrm{Dom}(D)=
\left\lbrace a\in\ell^2(\Gamma)\ \middle|\ \sum_{\gamma\in\Gamma}\gamma^2|a_\gamma|^2<\infty\right\rbrace .
```

The spectrum is $\Gamma$. To see that it accounts for every nontrivial zeta zero, apply the transfer from the group’s bounded coefficient. Any hypothetical off-axis root of $X$ would make every test multiplier vanish there, while a compactly supported test has a nonvanishing multiplier at that point. This gives the full zero-set identity in the problem statement. Each distinct ordinate has a one-dimensional eigenspace. For a test class, the spectral mass at $\gamma$ is $m_\gamma|\widehat f(\gamma)|^2$. [Parseval](Lean/HilbertPolya/Parseval.lean#L42) · [Density](Lean/HilbertPolya/Identification.lean#L47) · [Maximal graph](Lean/HilbertPolya/Identification.lean#L83) · [Single-coordinate eigenspaces](Lean/HilbertPolya/Diagonal.lean#L142) · [Full zero-set identity](Lean/HilbertPolya/Identification.lean#L122)

## Reproduce the Lean check

From the repository root, with Lean managed by `elan`, run

```sh
cd Lean
lake exe cache get
lake build
lake env lean Audit.lean
```

The pinned Lean 4.35.0 build and dependency audit both exited successfully. For the aggregate positivity theorem and both operator theorems, Lean reports `propext`, `Classical.choice`, and `Quot.sound`. Lean 4.33.1 checked an earlier proof. [Toolchain](Lean/lean-toolchain) · [Dependency and axiom report](Lean/verification/aggregate-operator-audit.txt) · [Earlier 4.33.1 build](Lean/verification/frozen-operator-verified.txt)

The [manuscript](research/58_weil_positivity_from_a_prime_window_estimate_revised.pdf) gives the contour argument, dilation construction and spectral identification. Its [LaTeX source](research/58_weil_positivity_from_a_prime_window_estimate_revised.tex) is included. The [research logs](research/) trace the mathematical attempts that led to the formal theorem. The [scripts](scripts/) and [data](data/) accompany the numerical experiments discussed there.
