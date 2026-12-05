import HilbertPolya.ArchCausalTransfer
import HilbertPolya.GammaBoundary
import HilbertPolya.PoleHalves
import HilbertPolya.ThetaIdentification
import HilbertPolya.PrimeWindowTransfer
import HilbertPolya.XiLogDerivative

noncomputable section
open Complex Filter MeasureTheory
namespace HilbertPolya.Weil
open CutoffEstimate

/-- Subexponential bounds for the translated correlation of one complete test
on a cofinal sequence of intervals. -/
def PrimeCorrelationWindows (f : tests) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (C : ℝ) (U : ℕ → ℝ), (∀ n, 0 ≤ U n) ∧
    Tendsto U atTop atTop ∧ ∀ n, ∀ u ∈ Set.Icc (120/121*U n) (122/121*U n),
      |primeCorrelation f u| ≤ C * Real.exp (ε*u)

/-- The physical density is built from the causal gamma kernel, the two
polynomial factors of xi, and the oriented prime-power sum. -/
theorem signedWindowData_of_correlationWindows (hψ : GammaHarmonicLimit)
    (f : tests) (hw : PrimeCorrelationWindows f) : Nonempty (SignedWindowData f) := by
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
    _ _ hw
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

/-- Per-test correlation windows suffice for the actual Laplace cutoffs. -/
theorem primeCutoffTransfer_of_correlationWindows (hψ : GammaHarmonicLimit)
    (hw : ∀ f : tests, PrimeCorrelationWindows f) :
    PrimeCutoffTransfer :=
  primeCutoffTransfer_of_signed_windows (fun f =>
    signedWindowData_of_correlationWindows hψ f (hw f))

/-- For a correlation bounded on the positive half-line, every interval
centered at a natural number has the required bound. -/
theorem primeCorrelationWindows_of_bounded (f : tests) {C : ℝ}
    (hb : ∀ u : ℝ, 0 ≤ u → |primeCorrelation f u| ≤ C) : PrimeCorrelationWindows f := by
  have hC : 0 ≤ C := (abs_nonneg _).trans (hb 0 le_rfl)
  intro ε hε
  refine ⟨C, fun n : ℕ => (n : ℝ), fun n => Nat.cast_nonneg n, tendsto_natCast_atTop_atTop, ?_⟩
  intro n u hu
  have hu₀ : 0 ≤ u :=
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 120/121) (Nat.cast_nonneg n)).trans hu.1
  calc
    |primeCorrelation f u| ≤ C := hb u hu₀
    _ = C * 1 := (mul_one C).symm
    _ ≤ C * Real.exp (ε*u) := mul_le_mul_of_nonneg_left
      (Real.one_le_exp (mul_nonneg hε.le hu₀)) hC

theorem primeCutoffTransfer_of_gamma_and_windows (hψ : GammaHarmonicLimit)
    (hw : SparsePrimeWindows) : PrimeCutoffTransfer :=
  primeCutoffTransfer_of_correlationWindows hψ (actual_primeCorrelation_windows hw)

end HilbertPolya.Weil
