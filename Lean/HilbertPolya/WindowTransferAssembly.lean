import HilbertPolya.PrimeWindowTransfer
import HilbertPolya.PrimeCausalNull
import HilbertPolya.ThetaIdentification

noncomputable section
open MeasureTheory
namespace HilbertPolya.Weil
open CutoffEstimate

/-- Each test has one causal density. The same density supplies both signed
crossings and the entire correction for every local cutoff sequence. -/
theorem primeCutoffTransfer_of_windows_and_density (hw : SparsePrimeWindows)
    (hdensity : ∀ f : tests, ∃ a : Signal, HasCompactSupport (positivePart f - a) ∧
      (∀ z : ℂ, 1 < z.re → Integrable (damp a z)) ∧
      (∀ z : ℂ, 1 < z.re →
        centeredXi z * laplace a z = multiplier f.val z * deriv centeredXi z) ∧
      (∀ u : ℝ, (primeCorrelation f u : ℂ) = a u + a (-u))) :
    PrimeCutoffTransfer := by
  apply primeCutoffTransfer_of_signed_windows
  intro f
  obtain ⟨a, hc, hi, ha, hs⟩ := hdensity f
  exact signedWindowData_of_one_sided_density f thetaTransform_eq_centeredXi a hc hi ha hs
    (actual_primeCorrelation_windows hw f)

end HilbertPolya.Weil
