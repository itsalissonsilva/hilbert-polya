import HilbertPolya.ArchCausalTransfer
import HilbertPolya.GammaBoundary
import HilbertPolya.PoleHalves
import HilbertPolya.ThetaIdentification
import HilbertPolya.PrimeWindowTransfer
import HilbertPolya.XiLogDerivative

noncomputable section
open Complex MeasureTheory
namespace HilbertPolya.Weil
open CutoffEstimate

/-- The physical density is built from the causal gamma kernel, the two
polynomial factors of xi, and the oriented prime-power sum. -/
theorem primeCutoffTransfer_of_gamma_and_windows (hψ : GammaHarmonicLimit)
    (hw : SparsePrimeWindows) : PrimeCutoffTransfer := by
  apply primeCutoffTransfer_of_signed_windows
  intro f
  let a := gammaHalf f + polePair f
  have hlo : ∃ R : ℝ, ∀ t : ℝ, t < -R → a t = 0 := by
    obtain ⟨R, hR⟩ := gammaHalf_lower_support f
    obtain ⟨S, hS⟩ := polePair_lower_support f
    refine ⟨max R S, fun t ht => ?_⟩
    have htR : t < -R := by linarith [le_max_left R S]
    have htS : t < -S := by linarith [le_max_right R S]
    simp [a, hR t htR, hS t htS]
  have hd (z : ℂ) : damp a z = damp (gammaHalf f) z + damp (polePair f) z := by
    funext t
    simp [a, damp, add_mul]
  apply signedWindowData_of_arch_density f thetaTransform_eq_centeredXi a hlo
    (fun z hz => by
      rw [hd]
      exact ((gammaHalf_transform hψ f (z := z) (by linarith)).1).add
        (polePair_transform f z (by linarith)).1)
    _ _ (actual_primeCorrelation_windows hw f)
  · intro t
    rw [gammaHalf_reflection hψ f t]
    change _ = gammaHalf f t + polePair f t + (gammaHalf f (-t) + polePair f (-t))
    linear_combination -(polePair_reflection f t)
  · intro z hz
    obtain ⟨hg, eg⟩ := gammaHalf_transform hψ f (z := z) (by linarith)
    obtain ⟨hp, ep⟩ := polePair_transform f z (by linarith)
    have ha : laplace a z = laplace (gammaHalf f) z + laplace (polePair f) z := by
      change (∫ t, damp a z t) = _
      rw [hd]
      exact integral_add hg hp
    rw [ha, eg, ep, centeredXi_euler_derivative (z := z) (by linarith)]
    ring

end HilbertPolya.Weil
