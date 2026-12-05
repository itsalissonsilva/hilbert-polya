# The Weil dilation generator in Lean

The revised Lean source states `HilbertPolya.Weil.prime_dilation_of_positive`. Positivity of the prime-side Weil form is its sole premise. The proof constructs the self-adjoint generator, uses its unitary dilation orbits to bound prime correlations, and identifies its full graph and spectrum. The arithmetic entry point `prime_dilation_of_sparsePrimeWindows` uses the conductor-one windows to supply positivity. [Both declarations](HilbertPolya/PrimeDilationFromWindows.lean)

**Verification status.** Lean 4.35.0 checked the aggregate proof and the final operator theorem. The proof-dependency audit traces the positivity declaration to the exterior rectangle totals, the shrinking-strip bound and convergence to the form. It checks that individual-root transfer and detection are absent from that declaration. All three printed theorems report only `propext`, `Classical.choice`, and `Quot.sound`. The separate arithmetic import stopped before Lean checked a closed window witness. [Build](verification/aggregate-operator-build.txt) · [Theorem types, proofs and axioms](verification/aggregate-operator-audit.txt) · [Earlier proof at ca1336e](verification/revised-operator-audit.txt#L390) · [Arithmetic import log](verification/original-direct-fallback/20261204T175845872614Z/lean-output.txt)

## Reproduce the checks

From this directory, using Lean 4.35.0, run

```sh
lake exe cache get
lake build
lake env lean Audit.lean
lake env lean verification/AggregateAudit.lean
```

Lake uses the committed manifest and mathlib revision `56a005855ea17e0b0958f73ec801ae140b0a1679`. The audit prints theorem types, including their explicit hypotheses, and prints their axiom dependencies. An implication with hypotheses can pass both checks while those hypotheses still require proofs.

## The operator

The test space consists of finite complex linear combinations of translates of $(1/4-\partial_u^2)h$, for compactly supported smooth $h$. The norm comes from the mixed prime-power sum and archimedean integral in `Weil.form`. The separated completion identifies precisely the vectors at zero distance. Translations act isometrically on that completion. The construction of the space, group and strong derivative uses the prime form throughout. [Weil form](HilbertPolya/Weil.lean) · [Weil completion and generator](HilbertPolya/WeilDilation.lean)

The graph of $D$ consists of the pairs $(x,y)$ for which $t\mapsto U_t x$ has strong derivative $-iy$ at zero. The theorem `StrongGenerator.isSelfAdjoint` proves density of the domain and equality with the adjoint for this generator of a strongly continuous unitary group. For the prime form, `prime_generator_of_positive` takes just the sign of $Q$. It proves integrability, continuity and self-adjointness using the prime-side formulas. The subsequent spectral identification also proves the differential action on tests, $D[f]=[-i f']$. [Stone theorem](HilbertPolya/Stone.lean) · [Prime generator](HilbertPolya/PrimeOperator.lean) · [Test derivatives](HilbertPolya/TestDerivative.lean)

## From positivity to the spectrum

1. Fix a complex test $f$ and a good height $R$. The arithmetic cutoff cancels the total residues on each of the two exterior rectangles. For arbitrarily small admissible $\delta>0$, the full total therefore equals the central sum, whose real part is at least $-K_f N_R\delta^2$. Here $N_R$ counts the roots of the full rectangle with multiplicity. Shrinking $\delta$ at this fixed height gives a nonnegative total. Along good heights tending to infinity the totals converge to $\Re Q(f,f)$. This argument applies directly to finite complex combinations. [Exterior cancellation](HilbertPolya/AggregateCutoff.lean) · [Strip bound](HilbertPolya/AggregateStrip.lean) · [Contour limit](HilbertPolya/WeilContour.lean)
2. Starting with positivity, Stone's theorem gives the generator of the completed prime-side dilation group. Cauchy–Schwarz and unitarity give $|B_f(t)|\leq\|U_t[f]\|\,\|[f]\|=\Re Q(f,f)$ for every real $t$. In particular the cofinal intervals with centers $U_n=n$ satisfy the correlation estimate. The two causal crossing identities then supply `PrimeCutoffTransfer` for these orbits, with one entire correction per test. [Unitary orbit bound](HilbertPolya/WeilDilation.lean) · [Correlation windows](HilbertPolya/ArithmeticCutoff.lean) · [Cutoffs from bounded correlations](HilbertPolya/WindowCutoff.lean)
3. The transfer from the unitary orbits and the full explicit formula give the Fourier norm. At each distinct signed ordinate $\gamma$ the sample is $\sqrt{m_\gamma}\,\widehat f(\gamma)$, where $m_\gamma$ is the analytic order of $\zeta$. Translation invariance and a nonvanishing sample at each ordinate give density. In the resulting unitary coordinates $D$ multiplies by $\gamma$ on the maximal domain $\{a\in\ell^2:(\gamma a_\gamma)_\gamma\in\ell^2\}$. Each distinct ordinate gives a one-dimensional eigenspace. In unscaled Fourier coordinates the spectral mass at $\gamma$ is $m_\gamma|\widehat f(\gamma)|^2$. [Parseval identity](HilbertPolya/Parseval.lean) · [Sample weights](HilbertPolya/Samples.lean) · [Density](HilbertPolya/Synthesis.lean) · [Diagonal model](HilbertPolya/Diagonal.lean)

To identify the full set of complex zero locations, take any nontrivial zero $\rho$ and put $w=\rho-1/2$. If $\mathrm{Re}\,w\ne0$, the transfer from the bounded orbit forces $J_f(w)=0$ for every test, yet a localized deflated test has $J_f(w)\ne0$. Thus $\rho=1/2+i\,\mathrm{Im}\,\rho$ and its ordinate is a spectral coordinate. Conversely, every coordinate is the ordinate of a critical-line zero. These are the two inclusions proved in `generator_zero_locations`. [Detecting tests](HilbertPolya/Detection.lean) · [Full spectral identification](HilbertPolya/Identification.lean)

## Proof boundary

`prime_dilation_of_positive` uses the explicit formula proved in this project. The lower-level `prime_dilation_spectral_theorem` accepts the cutoff estimate and the mixed explicit formula as separate hypotheses, and `prime_dilation_fourier_model` gives the corresponding graph in Fourier coordinates. [Positive-form theorem](HilbertPolya/PrimeDilationFromWindows.lean) · [Cutoff theorems](HilbertPolya/PrimeOperator.lean)

The proof of integrability isolates the contribution at $\log 2$ using a small test and its translate. All higher prime jumps vanish on their sum, and the jump at $2$ is strictly positive. Write $P$ for the diagonal prime sum. For a hypothetical nonintegrable diagonal $v$, the totalized Bochner integral vanishes and positivity gives $P(v)\le 0$. An integrable test $w$ with $P(w)=|P(v)|+1$ comes from scaling the prime-$2$ test. Both $w+v$ and $w-v$ have nonintegrable diagonals. The sum of their prime values would therefore be nonpositive, whereas the prime parallelogram identity gives $2(P(w)+P(v))>0$. The pointwise product bound gives absolute integrability for mixed tests. [Prime witness](HilbertPolya/PrimeWitness.lean) · [Integrability from positivity](HilbertPolya/PositivityIntegrable.lean)

`signedRampMoment_uniform_arithmetic` bounds the actual signed ramp moments uniformly in the order. Its proof uses the prime-power Euler series, pole regularization and Mellin moments of the modular theta integral on the full fixed Cauchy disk. Given sparse windows, `arithmetic_local_mass_windows` transfers that bound to the integral of the absolute normalized ramp on every fixed-radius subwindow of Log 55 (5). [Euler transform](HilbertPolya/RampEuler.lean) · [Theta disk](HilbertPolya/ThetaDisk.lean) · [Uniform moments](HilbertPolya/ArithmeticMoments.lean) · [Local mass](HilbertPolya/LocalRampMass.lean)

The original arithmetic source is pinned to commit `40e56bab026552e089d7afcfeff08d2defb9c005` and Lean 4.33.1. The conductor-one normalization can be checked on Lean 4.35 by running `lake env python upstream/check_normalization.py PATH_TO_UPSTREAM_GIT` here. The script selects the definitions and elementary lemmas directly from those Git objects. It checks that the character sum vanishes and that the family bound has the required quantifiers. Existence of the families is a separate arithmetic obligation. [Normalization](upstream/WindowNormalization.lean) · [Pinned family comparison](https://github.com/homeowmorphism/riemann-hypothesis-original/blob/40e56bab026552e089d7afcfeff08d2defb9c005/src/Development/AutomorphicArithmetic/PrimitiveCosets/LevelGmLeOnFamilyScales.lean#L26-L28)

Lean 4.33.1 re-elaborated the original comparison source. Its specialization at conductor one takes a tied family with sufficiently late intervals. The native bridge consumes `TopG` and `HostExW (3/2) (GChi PChar.one).req` and concludes the project's actual `SparsePrimeWindows`. The separate source for an unconditional family witness uses `GlobalTheory.Fc.forall_goal_of_shape_of_hyps` for `TopG` and `UpperTheory.Top.supplyChi` for the host. Its local check reaches the missing first import, `EveryCharacterOfLiteratureOfVWin.olean`. The four upstream roots of that extraction together reach 175,173 original modules at file level. [Original comparison check](verification/original-comparison-source.txt) · [Native bridge](upstream/NativeSparseFromSupply.lean) · [Bridge output](verification/native-bridge.txt) · [Family extraction](upstream/NativeFamilySupply.lean) · [Import count](verification/native-supply-imports.txt) · [Supply import error](verification/native-supply-attempt.txt)

With an existing compiled checkout, the arithmetic-only build command is

```sh
python upstream/check_native_bridge.py ORIGINAL_CHECKOUT ORIGINAL_OBJECT_DIR LEAN_4_33_1 --with-supply
```

Here `ORIGINAL_OBJECT_DIR` contains the `Development` and `Formalism` module directories. The script checks the upstream commit, mathlib pin and compiler version, then elaborates the bridge and family witness. [Bridge check](upstream/check_native_bridge.py)

The direct window import is `PrincipalSupply.principal_windows` at principal-audit commit `ac1a412d78ef04ca964e69f3f355bfdbbbb4e35f`. It bounds the same centered prime sum on the entire interval. The client substitutes `1/2 + η` and `max Y 1`. The `TopMainZj` import in `PrincipalDirect` reaches 157,603 original modules. The local restore checked all 350,374 published member digests and mounted all 175,187 original `.olean` objects, including `FieldChi` and `TopMainZj`. The trusted inputs for those originals are the distributed compiled objects. The principal-audit client sources are elaborated locally. [Minimal client](upstream/PrincipalWindowWitness.lean) · [Archive digest verification](verification/frozen-archive-layers.txt) · [Restored module verification](verification/frozen-archive-objects-ready.txt) · [Initial missing import](verification/principal-direct-required-import.txt)

On a machine with the frozen original objects, the following commands build the native operator, check the 23 pinned principal-audit sources, and apply the operator theorem to the closed witness. `PRINCIPAL_AUDIT_GIT` is a Git checkout containing the principal-audit commit above. The second command prints the final theorem and its axioms if the build succeeds.

```sh
python upstream/build_frozen_operator.py HilbertPolya.PrimeDilationFromWindows --audit
python upstream/check_principal_witness.py --principal-repo PRINCIPAL_AUDIT_GIT --original-lib ORIGINAL_OBJECT_DIR --final
```

### What the arithmetic formalization proves

* `PrimeJumps.normalizedRamp_weak` proves the distributional jump identity for the actual prime-power ramp on every finite interval $[0,b]$. For smooth real $C$ with $C=C'=0$ at the endpoints, the prime sum has coefficients $+\Lambda(n)/\sqrt n$. The continuous term is $-\int_0^b e^{t/2}C(t)\,dt$. Both exponential moments vanish for the actual even real autocorrelation of every complex test. Thus a translate supported inside the integration interval cancels the continuous term. [Prime jumps](HilbertPolya/PrimeJumps.lean) · [Pole moments](HilbertPolya/PoleMoments.lean)
* The explicit theta series has a Gaussian majorant. In particular, the weight $|k(r+s)|e^{br+502s}$ is integrable on the whole positive quadrant for every real $b$. The finite Laplace cutoffs and test multipliers are entire. [Theta bounds](HilbertPolya/ThetaMoment.lean) · [Finite cutoffs](HilbertPolya/FiniteCutoff.lean) · [Compact transforms](HilbertPolya/EntireTransforms.lean)
* On $\delta\le\Re z\le b$, the two signed crossings together with the discarded causal tail give an error at most $A e^{-\delta U/2}$ given the signed identity and the good-window bound for $B_f(u)=\Re Q(T_u f,f)$. The proof uses the original arithmetic theta series and applies to each full complex test. The coarse growth bound for $B_f$ follows directly from the compact prime correlations. [Crossing estimate](HilbertPolya/CutoffEstimate.lean) · [Global growth](HilbertPolya/GlobalCorrelation.lean)

The arithmetic version `prime_dilation_of_signed_windows` isolates the remaining inputs in `SignedWindowData`. For each test these are the reflected theta-null identity, the signed crossing identity with a common entire correction, and the following estimate. For every $\varepsilon>0$ there must be $C$ and $U_n\to\infty$ such that

$$
|B_f(u)|\le C e^{\varepsilon u}\qquad
(120U_n/121\le u\le122U_n/121).
$$

The theorem `actual_primeCorrelation_windows` proves the displayed estimate from `SparsePrimeWindows` for each full complex test. The exact modular theta transform equals the project's centered xi on all of ℂ. One causal density gives the two signed crossings and the same entire correction for every compact set and tolerance. Its components are the oriented prime powers, a convolution with an integrable gamma kernel, and the two causal pole terms. The opposite poles cancel after physical reflection by the two test moments. [Correlation windows](HilbertPolya/PrimeWindowTransfer.lean) · [Theta transform](HilbertPolya/ThetaIdentification.lean) · [Causal identities](HilbertPolya/PrimeCausalNull.lean) · [Oriented primes](HilbertPolya/PrimeJumpTransform.lean) · [Gamma reflection](HilbertPolya/GammaBoundary.lean) · [Pole terms](HilbertPolya/PoleHalves.lean)

The revised cutoff source uses the same gamma identity for both `primeCutoffTransfer_of_sparsePrimeWindows` and `primeCutoffTransfer_of_bounded_primeCorrelation`. Euler's gamma approximants converge uniformly on vertical strips by a two-real-endpoint error estimate. Their finite logarithmic derivatives give the digamma harmonic limit used by the physical gamma identity. [Cutoff theorems](HilbertPolya/WindowCutoff.lean) · [Gamma limit](HilbertPolya/GammaHarmonic.lean)

For two independent complex tests the finite-circle integral gives the mixed residues, including analytic multiplicity and evaluation at the conjugate ordinate. A theta-moment bound and Jensen's formula give absolute convergence. An exhausting sequence of rectangles controls both horizontal integrals, and Fourier inversion evaluates the right vertical integral. Passing to the limit proves `mixedWeil_explicitFormula` before any use of sparse windows. [Mixed residues](HilbertPolya/WeilResidues.lean) · [Absolute convergence](HilbertPolya/WeilAbsoluteConvergence.lean) · [Horizontal bounds](HilbertPolya/XiHorizontalBounds.lean) · [Contour limit](HilbertPolya/WeilContour.lean) · [Assembled formula](HilbertPolya/PrimeDilationFromWindows.lean)
