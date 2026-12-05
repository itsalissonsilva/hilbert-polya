# A prime-side Hilbert–Pólya operator in Lean

## Problem statement

Can the primes be used to construct a self-adjoint dilation operator *D* whose spectrum recovers **every nontrivial zero** of the Riemann zeta function? The Hilbert–Pólya approach seeks the following equality of sets.

```math
\lbrace \rho \mid \rho \text{ is a nontrivial zero of } \zeta \rbrace
= \lbrace \tfrac{1}{2} + i\gamma \mid \gamma \in \sigma(D) \rbrace .
```

**Checked result.** This repository formalizes the analytic and operator-theoretic part of a conditional proof of the Riemann hypothesis (RH). Given the prime estimate `SparsePrimeWindows`, Lean constructs *D* from the Weil form, proves self-adjointness, and identifies its spectrum as above. A self-adjoint operator has real spectrum, so the identity places every nontrivial zero on the line with real part ½. An unconditional proof along this route still requires a checked proof of the prime estimate. [Operator theorem](Lean/HilbertPolya/PrimeDilationFromWindows.lean#L21) · [Printed theorem and axioms](Lean/verification/frozen-operator-audit.txt)

## From prime windows to RH and the dilation operator

The arithmetic input concerns a weighted sum over prime powers. Let Λ be the von Mangoldt function and let $\gamma_E$ denote Euler’s constant. After subtracting the main terms, the remainder is

```math
R(x)=\sum_{1\le n\le\lfloor x\rfloor}\Lambda(n)\left(\frac{x}{n}-1\right)
-x\log x+(1+\gamma_E)x.
```

`SparsePrimeWindows` says that for each $\eta>0$ and every real threshold *Y*, one can find $Z\ge\max(Y,1)$ such that

```math
R(x)\le x^{1/2+\eta}\qquad\text{for every }x\in[Z,Z^{3/2}].
```

1. **Supply the windows (open step).** In the proposed route from Alpöge’s arithmetic development, families for the trivial character at conductor one supply arbitrarily late intervals. A checked comparison converts such a family into the displayed bound on the whole interval. The local run stopped during import, before Lean checked the proof supplying the family or audited its dependencies for reliance on zero exclusion. [Definition](Lean/HilbertPolya/PrimeWindow.lean#L17) · [Checked bridge](Lean/verification/native-bridge.txt) · [Proposed family proof](Lean/upstream/OriginalPrimeDilation.lean#L88)

2. **Control translated tests.** Signed moment estimates turn the one-sided bound on *R* into a bound on the integral of the absolute value of the normalized remainder over short intervals. An exact prime-power identity then bounds the translated Weil correlation $B_f(u)=\operatorname{Re}Q(T_u f,f)$ by $C e^{\varepsilon u}$ in absolute value on windows tending to infinity, for each $\varepsilon>0$. This holds for every complex test *f*, including finite combinations with mixed coefficients. [Local integral bound](Lean/HilbertPolya/LocalRampMass.lean#L81) · [Correlation estimate](Lean/HilbertPolya/PrimeWindowTransfer.lean#L20)

3. **Pass from correlations to zeros.** Write $X(z)$ for the centered xi function, with $z=s-1/2$, and $J_f$ for the transform of the test autocorrelation. The exact theta, gamma and pole identities give finite Laplace cutoffs $F_n$ for which $X F_n$ converges locally uniformly to $J_f X' + X E_f$ on neighborhoods in the right half-plane, with one entire correction $E_f$ for the test. At a zero of order *m*, the limit must vanish to order at least *m*. Since $X'$ vanishes only to order *m* − 1, this forces $J_f$ to vanish there. Reflection gives the same conclusion in the left half-plane. [Theta identity](Lean/HilbertPolya/ThetaIdentification.lean#L92) · [Cutoff theorem](Lean/HilbertPolya/WindowCutoff.lean#L8) · [Vanishing at a zero](Lean/HilbertPolya/WeilTransfer.lean#L70)

4. **Deduce RH by detecting zeros.** At any candidate off-axis zero of centered xi, the proof constructs a test whose multiplier is nonzero there. This contradicts step 3. Every nontrivial zeta zero therefore has real part ½. Lean expresses this conclusion directly as mathlib’s `RiemannHypothesis`. [Detecting tests](Lean/HilbertPolya/Detection.lean#L143) · [RH from window transfer](Lean/HilbertPolya/ZeroDetection.lean#L33)

5. **Prove positivity of the Weil form.** A second consequence of step 3 gives the operator construction. The independently proved mixed explicit formula expresses the quadratic form as a sum over all zeros, counted with multiplicity. Off-axis terms vanish by step 3, and on-axis terms are nonnegative. This gives positivity on the whole complex test space, using the transfer estimate directly. [Mixed explicit formula](Lean/HilbertPolya/PrimeDilationFromWindows.lean#L11) · [Positivity proof](Lean/HilbertPolya/WeilTransfer.lean#L91)

6. **Construct the generator and identify its spectrum.** Quotient the test space by its zero-norm vectors and complete it. Translations extend to a strongly continuous unitary group, so Stone’s theorem gives its self-adjoint generator *D*. The explicit formula also gives a weighted Fourier norm identity. Density of the Fourier samples makes the resulting isometry onto, taking *D* to multiplication by the signed zero ordinate. Step 4 then identifies the **full** nontrivial zero set with the image of this spectrum. [Prime-side generator](Lean/HilbertPolya/PrimeOperator.lean#L12) · [Fourier norm](Lean/HilbertPolya/Parseval.lean#L42) · [Density](Lean/HilbertPolya/Synthesis.lean#L100) · [Full zero-set identity](Lean/HilbertPolya/Identification.lean#L107)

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
