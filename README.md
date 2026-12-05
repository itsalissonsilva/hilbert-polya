# A prime-side Hilbert–Pólya operator in Lean

## Problem statement

Can one construct a self-adjoint operator from the primes whose spectrum gives the imaginary parts of **all** nontrivial zeros of the Riemann zeta function? If an operator $D$ satisfies the identity below, self-adjointness forces its spectrum to be real, so every nontrivial zero lies on the critical line.

$$
\{\rho : \rho \text{ is a nontrivial zeta zero}\}
= \left\{ \tfrac12+i\gamma : \gamma\in\sigma(D) \right\}.
$$

**Checked result.** Assuming one explicit estimate on primes, called `SparsePrimeWindows`, the Lean development constructs $D$ on the Hilbert space obtained from the prime-side Weil form and proves this identity. The estimate is a hypothesis of the checked theorem. Establishing it unconditionally remains the open step in this repository. [Theorem source](Lean/HilbertPolya/PrimeDilationFromWindows.lean#L21) · [Printed theorem and axioms](Lean/verification/frozen-operator-audit.txt)

## The arithmetic hypothesis

Let $\Lambda$ be the von Mangoldt function and $\gamma_E$ Euler’s constant. Define the remainder

$$
R(x)=\sum_{1\le n\le\lfloor x\rfloor}\Lambda(n)\left(\frac{x}{n}-1\right)
-x\log x+(1+\gamma_E)x.
$$

For every $\eta>0$ and every real $Y$, the hypothesis requires some $Z\ge\max(Y,1)$ such that

$$
R(x)\le x^{1/2+\eta}\qquad\text{for every }x\in[Z,Z^{3/2}].
$$

This is a one-sided bound on a whole interval. The interval may depend on both $\eta$ and $Y$. The separate attempt to derive this estimate from the pinned upstream arithmetic development stopped during import, before Lean checked the proposed witness. [Lean definition](Lean/HilbertPolya/PrimeWindow.lean#L17) · [Proposed arithmetic witness](Lean/upstream/OriginalPrimeDilation.lean)

## The operator

The construction starts with test functions and the Weil form, completes the resulting inner-product space, and takes the generator of dilations. Under the hypothesis above, the proof identifies the generator with multiplication by $\gamma$ in a Fourier coordinate system indexed by distinct zero ordinates. Its domain consists of the square-summable vectors $a$ for which $\sum_\gamma \gamma^2 |a_\gamma|^2<\infty$. A zero of multiplicity $m_\gamma$ contributes weight $m_\gamma$ to the squared norm of its Fourier sample. Each distinct ordinate indexes one coordinate. [Construction and spectral model](Lean/README.md#the-operator)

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
