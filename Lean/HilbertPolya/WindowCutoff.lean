import HilbertPolya.ArithmeticCutoff
import HilbertPolya.GammaHarmonic

namespace HilbertPolya.Weil

/-- The sparse untwisted prime estimate suffices for the actual Weil cutoffs.
The same entire correction works for both crossings of each complex test. -/
theorem primeCutoffTransfer_of_sparsePrimeWindows (hw : SparsePrimeWindows) :
    PrimeCutoffTransfer :=
  primeCutoffTransfer_of_gamma_and_windows GammaEuler.harmonic_limit hw

/-- A bounded positive-time orbit supplies the same analytic transfer as
arithmetic correlation windows, with a bound specific to each test. -/
theorem primeCutoffTransfer_of_bounded_primeCorrelation
    (hb : ∀ f : tests, ∃ C : ℝ, ∀ u : ℝ, 0 ≤ u → |primeCorrelation f u| ≤ C) :
    PrimeCutoffTransfer := by
  apply primeCutoffTransfer_of_correlationWindows GammaEuler.harmonic_limit
  intro f
  obtain ⟨C, hC⟩ := hb f
  exact primeCorrelationWindows_of_bounded f hC

end HilbertPolya.Weil
