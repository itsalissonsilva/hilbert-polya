import HilbertPolya.ArithmeticCutoff
import HilbertPolya.GammaHarmonic

namespace HilbertPolya.Weil

/-- The sparse untwisted prime estimate suffices for the actual Weil cutoffs.
The same entire correction works for both crossings of each complex test. -/
theorem primeCutoffTransfer_of_sparsePrimeWindows (hw : SparsePrimeWindows) :
    PrimeCutoffTransfer :=
  primeCutoffTransfer_of_gamma_and_windows GammaEuler.harmonic_limit hw

end HilbertPolya.Weil
