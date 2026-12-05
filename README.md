# A prime-side Hilbert–Pólya operator in Lean

## Problem statement

Can the primes be used to construct a self-adjoint dilation operator *D* whose spectrum recovers **every nontrivial zero** of the Riemann zeta function? The Hilbert–Pólya approach seeks the following equality of sets.

```math
\lbrace \rho \mid \rho \text{ is a nontrivial zero of } \zeta \rbrace
= \lbrace \tfrac{1}{2} + i\gamma \mid \gamma \in \sigma(D) \rbrace .
```

**Checked result.** The proof uses the untwisted sparse-window prime estimate from Alpöge’s work. Lean verifies the construction and spectral identification of the prime-side dilation operator from that estimate. Given the prime estimate `SparsePrimeWindows`, Lean constructs *D* from the Weil form, proves self-adjointness, and identifies its spectrum as above. A self-adjoint operator has real spectrum, so the identity places every nontrivial zero on the line with real part ½. An unconditional proof along this route still requires a checked proof of the prime estimate. [Operator theorem](Lean/HilbertPolya/PrimeDilationFromWindows.lean#L21) · [Printed theorem and axioms](Lean/verification/frozen-operator-audit.txt)

## From prime windows to RH and the dilation operator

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

Lean starts in this log coordinate with the translations $T_t f(u)=f(u-t)$. The arithmetic enters through the **Hilbert space** on which those translations act. The prime-side Weil form $Q$ supplies the norm on test vectors. The steps below explain why the prime estimate gives that space a self-adjoint generator and how its spectrum recovers the zeros. [Test space and translations](Lean/HilbertPolya/Weil.lean#L19) · [Generator on tests](Lean/HilbertPolya/Identification.lean#L92)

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

### 3. Pass from correlations to zeros

Write $X(z)=\xi(1/2+z)$ for the centered xi function and $J_f$ for the transform of the symmetrized test autocorrelation. Form the finite Laplace cutoff $F_{f,T}$ of $B_f$. The theta identity, the gamma and pole terms, and the estimate from step 2 give

```math
F_{f,T}(z)=\int_0^T e^{-zu}B_f(u)\,du,\qquad
X(z)F_{f,T_n}(z)\longrightarrow J_f(z)X'(z)+X(z)E_f(z).
```

The convergence is locally uniform on a neighborhood of each point in the right half-plane. The cutoffs $T_n\to\infty$ may depend on the neighborhood, while the entire correction $E_f$ depends only on *f*. At a zero *w* of order *m*, the limit must vanish to order at least *m*. Since $X'$ has order *m* − 1 there, $J_f(w)=0$. Reflection gives the same conclusion in the left half-plane. [Cutoff definition](Lean/HilbertPolya/PrimeCutoff.lean#L12) · [Cutoff theorem](Lean/HilbertPolya/WindowCutoff.lean#L8) · [Vanishing at a zero](Lean/HilbertPolya/WeilTransfer.lean#L70)

### 4. Deduce RH by detecting zeros

At a hypothetical off-axis zero *w*, step 3 forces $J_f(w)=0$ for every test. The detection theorem constructs a test with $J_f(w)\ne0$ at that same point. Thus every zero of centered xi lies on the imaginary axis. Returning to the zeta variable gives

```math
\rho\text{ a nontrivial zeta zero}
\quad\Longrightarrow\quad X(\rho-\tfrac12)=0
\quad\Longrightarrow\quad \mathrm{Re}\,\rho=\tfrac12 .
```

Lean expresses the last implication as mathlib’s `RiemannHypothesis`. [Detecting tests](Lean/HilbertPolya/Detection.lean#L143) · [RH from window transfer](Lean/HilbertPolya/ZeroDetection.lean#L33)

### 5. Prove positivity of the Weil form

The operator construction also follows from step 3. The mixed explicit formula sums over every distinct zero *w* of *X*, with order $m_w$. The off-axis multipliers vanish by transfer, and the on-axis multipliers have nonnegative real part. Pairing opposite ordinates gives the Fourier norm identity

```math
\mathrm{Re}\,Q(f,f)
=\sum_{X(w)=0}m_w\,\mathrm{Re}\,J_f(w)
=\sum_{\gamma}m_\gamma\,|\widehat f(\gamma)|^2
\ge 0 .
```

Here $\gamma$ runs over distinct signed ordinates on the critical line and $m_\gamma$ is the corresponding zero multiplicity. This proves positivity for arbitrary complex tests directly from transfer and the explicit formula. [Mixed explicit formula](Lean/HilbertPolya/PrimeDilationFromWindows.lean#L11) · [Positivity](Lean/HilbertPolya/WeilTransfer.lean#L91) · [Fourier norm](Lean/HilbertPolya/Parseval.lean#L42)

### 6. Construct the generator and identify its spectrum

Write $[f]$ for the class of a test after quotienting by zero Weil norm. Complete in that norm. Translations extend to a strongly continuous unitary group $U_t[f]=[T_t f]$. Stone’s theorem gives its self-adjoint generator *D* with the same sign as the log-coordinate expression for $xp$.

```math
\left.\frac{d}{dt}U_t[f]\right|_{t=0}=-iD[f],
\qquad D[f]=[-i f'] .
```

By step 5, the sample map $(S[f])_\gamma=\sqrt{m_\gamma}\,\widehat f(\gamma)$ is an isometry. Its range is dense, so it extends to a unitary map on the completed space. Translation multiplies each sample by a phase; differentiation gives the spectral action

```math
(SU_t v)_\gamma=e^{-it\gamma}(Sv)_\gamma,\qquad
(SDv)_\gamma=\gamma(Sv)_\gamma\quad (v\in\mathrm{Dom}(D)).
```

This identifies the spectrum of the prime-side realization of the dilation generator. Step 4 ensures its ordinates account for the **full** nontrivial zero set. [Stone generator](Lean/HilbertPolya/WeilDilation.lean#L84) · [Differential action](Lean/HilbertPolya/Identification.lean#L92) · [Density](Lean/HilbertPolya/Synthesis.lean#L100) · [Full zero-set identity](Lean/HilbertPolya/Identification.lean#L107)

The RH implication through step 4 can be checked directly in Lean.

```lean
import HilbertPolya.PrimeDilationFromWindows
import HilbertPolya.ZeroDetection

open HilbertPolya.Weil

example (hw : SparsePrimeWindows) : RiemannHypothesis :=
  rh_of_windowTransfer (windowTransfer_of_primeCutoff (primeCutoffTransfer_of_sparsePrimeWindows hw))
```

## The operator

In these Fourier coordinates, $(Da)_\gamma=\gamma a_\gamma$. Its domain consists of the square-summable vectors *a* for which $\sum_\gamma \gamma^2 |a_\gamma|^2<\infty$. Each distinct ordinate indexes one coordinate. A zero of multiplicity $m_\gamma$ contributes weight $m_\gamma$ to the squared norm of its Fourier sample. [Construction and spectral model](Lean/README.md#the-operator)

## Reproduce the Lean check

From the repository root, with Lean managed by `elan`, run

```sh
cd Lean
lake exe cache get
lake build
lake env lean Audit.lean
```

The project pins Lean 4.35.0 and its mathlib revision. A separate build checked all 97 conditional operator modules under Lean 4.33.1. For `HilbertPolya.Weil.prime_dilation_of_sparsePrimeWindows`, the axiom audit reports only `propext`, `Classical.choice`, and `Quot.sound`. [Toolchain](Lean/lean-toolchain) · [4.33.1 build output](Lean/verification/frozen-operator-verified.txt) · [Audit source](Lean/Audit.lean)

The [research logs](research/) trace the mathematical attempts that led to the formal theorem. The [scripts](scripts/) and [data](data/) accompany the numerical experiments discussed there.
