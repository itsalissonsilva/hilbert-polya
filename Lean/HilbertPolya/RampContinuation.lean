import HilbertPolya.PrimeMoment
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.Analysis.Complex.RemovableSingularity

noncomputable section
open Complex Filter Set Metric ZetaAsymptotics
open scoped Topology
namespace HilbertPolya.Weil

def logDerivativeRamp (s : ℂ) : ℂ :=
  -deriv riemannZeta s / (s * (s - 1) * riemannZeta s) - 1 / (s-1)^2 +
    (1 + (Real.eulerMascheroniConstant : ℂ)) / (s-1)

private def rampNumerator (s : ℂ) : ℂ :=
  (1 + (Real.eulerMascheroniConstant : ℂ)) * s - 1 - deriv riemannZeta₁ s / riemannZeta₁ s

/-- Divided difference with the derivative at one filled in. -/
def regularizedRamp (s : ℂ) : ℂ := dslope rampNumerator 1 s / s

theorem regularizedRamp_eq {s : ℂ} (h₀ : s ≠ 0) (h₁ : s ≠ 1) (hζ : riemannZeta s ≠ 0) :
    regularizedRamp s = logDerivativeRamp s := by
  have hd := sub_ne_zero.mpr h₁
  have hZ : riemannZeta₁ s ≠ 0 := by
    intro h
    exact hζ (by simp [riemannZeta_eq_inv_sub_mul h₁, h])
  have hnum : rampNumerator 1 = 0 := by simp [rampNumerator]
  rw [regularizedRamp, dslope_of_ne _ h₁, slope_def_field, hnum, sub_zero]
  unfold rampNumerator logDerivativeRamp
  rw [deriv_riemannZeta_eq_neg_inv_sub_sq_mul_add h₁, riemannZeta_eq_inv_sub_mul h₁]
  field_simp [h₀, hd, hZ]
  ring

theorem differentiableAt_regularizedRamp {s : ℂ} (h₀ : s ≠ 0) (hZ : riemannZeta₁ s ≠ 0) :
    DifferentiableAt ℂ regularizedRamp s := by
  let U := {w : ℂ | riemannZeta₁ w ≠ 0}
  have ho : IsOpen U := isOpen_ne_fun differentiable_riemannZeta₁.continuous continuous_const
  have h1 : U ∈ 𝓝 (1 : ℂ) := ho.mem_nhds (by simp [U])
  have hnum : DifferentiableOn ℂ rampNumerator U := by
    intro w hw
    refine DifferentiableAt.differentiableWithinAt ?_
    unfold rampNumerator
    exact (((differentiableAt_id.const_mul _).sub_const _).sub
      ((differentiable_riemannZeta₁.deriv w).div (differentiable_riemannZeta₁ w) hw))
  exact (((Complex.differentiableOn_dslope h1).mpr hnum).differentiableAt
    (ho.mem_nhds hZ)).div differentiableAt_id h₀

/-- A nonvanishing check only on the small critical-strip cap suffices. -/
theorem regularizedRamp_disk
    (hlow : ∀ s : ℂ, 1/2 ≤ s.re → s.re ≤ 1 → |s.im| < 6 → s ≠ 1 → riemannZeta s ≠ 0) :
    DiffContOnCl ℂ regularizedRamp (ball 32 momentRate) := by
  apply DifferentiableOn.diffContOnCl
  rw [closure_ball _ (by norm_num [momentRate] : momentRate ≠ 0)]
  intro s hs
  have h₀ : s ≠ 0 := by rintro rfl; norm_num [mem_closedBall, dist_eq_norm, momentRate] at hs
  apply (differentiableAt_regularizedRamp h₀ ?_).differentiableWithinAt
  by_cases h₁ : s = 1
  · simp [h₁]
  have hz : riemannZeta s ≠ 0 := by
    by_cases hr : 1 < s.re
    · exact riemannZeta_ne_zero_of_one_lt_re hr
    · obtain ⟨hlo, him⟩ := ramp_disk_low_height hs (le_of_not_gt hr)
      exact hlow s hlo (le_of_not_gt hr) him h₁
  intro h
  exact hz (by simp [riemannZeta_eq_inv_sub_mul h₁, h])

end HilbertPolya.Weil
