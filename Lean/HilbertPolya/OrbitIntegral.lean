import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Shift

/-! Domain vectors obtained by integrating a strongly continuous group orbit. -/

noncomputable section
open MeasureTheory

namespace HilbertPolya

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedSpace ℂ H]
    [CompleteSpace H]

/-- The oriented integral of an orbit from zero to real time `t`. -/
def orbitIntegral (U : ℝ → H ≃ₗᵢ[ℂ] H) (x : H) (t : ℝ) : H :=
  ∫ s in 0..t, U s x

@[simp] theorem orbitIntegral_zero (U : ℝ → H ≃ₗᵢ[ℂ] H) (x : H) :
    orbitIntegral U x 0 = 0 := by simp [orbitIntegral]

theorem orbitIntegral_hasDerivAt (U : ℝ → H ≃ₗᵢ[ℂ] H)
    (hcont : ∀ x, Continuous (fun t => U t x)) (x : H) (t : ℝ) :
    HasDerivAt (orbitIntegral U x) (U t x) t :=
  intervalIntegral.integral_hasDerivAt_right ((hcont x).intervalIntegrable 0 t)
    (hcont x).aestronglyMeasurable.stronglyMeasurableAtFilter (hcont x).continuousAt

theorem orbitIntegral_hasDerivAt_zero (U : ℝ → H ≃ₗᵢ[ℂ] H)
    (h0 : ∀ x, U 0 x = x) (hcont : ∀ x, Continuous (fun t => U t x)) (x : H) :
    HasDerivAt (orbitIntegral U x) x 0 := by
  simpa only [h0] using orbitIntegral_hasDerivAt U hcont x 0

/-- Translating an integrated orbit shifts both endpoints. -/
theorem orbitIntegral_translate (U : ℝ → H ≃ₗᵢ[ℂ] H)
    (hadd : ∀ s t x, U (s + t) x = U s (U t x))
    (hcont : ∀ x, Continuous (fun t => U t x)) (x : H) (h t : ℝ) :
    U h (orbitIntegral U x t) = orbitIntegral U x (h + t) - orbitIntegral U x h := by
  unfold orbitIntegral
  let L := (U h).toLinearIsometry.toContinuousLinearMap
  calc
    _ = ∫ s in 0..t, L (U s x) :=
      (L.intervalIntegral_comp_comm ((hcont x).intervalIntegrable 0 t)).symm
    _ = ∫ s in 0..t, U (h + s) x := by
      apply intervalIntegral.integral_congr
      intro s _
      exact (hadd h s x).symm
    _ = ∫ s in h..h + t, U s x := by
      simpa only [add_zero] using
        (intervalIntegral.integral_comp_add_left (a := 0) (b := t) (fun s => U s x) h)
    _ = _ := (intervalIntegral.integral_interval_sub_left
      ((hcont x).intervalIntegrable 0 (h + t)) ((hcont x).intervalIntegrable 0 h)).symm

/-- Every integrated orbit is a strong-generator domain vector. -/
theorem orbitIntegral_orbit_hasDerivAt (U : ℝ → H ≃ₗᵢ[ℂ] H)
    (h0 : ∀ x, U 0 x = x) (hadd : ∀ s t x, U (s + t) x = U s (U t x))
    (hcont : ∀ x, Continuous (fun t => U t x)) (x : H) (t : ℝ) :
    HasDerivAt (fun h : ℝ => U h (orbitIntegral U x t)) (U t x - x) 0 := by
  simp only [orbitIntegral_translate U hadd hcont]
  have hshift : HasDerivAt (fun h : ℝ => orbitIntegral U x (h + t)) (U t x) 0 := by
    apply HasDerivAt.comp_add_const
    simpa only [zero_add] using orbitIntegral_hasDerivAt U hcont x t
  exact hshift.sub (orbitIntegral_hasDerivAt_zero U h0 hcont x)

end HilbertPolya
