import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section
open MeasureTheory

namespace HilbertPolya.Weil

/-- The untwisted real-variable remainder in Log 55 (1). -/
def ramp (x : ℝ) : ℝ :=
  (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n * (x / n - 1)) -
    x * Real.log x + (1 + Real.eulerMascheroniConstant) * x

def SparsePrimeWindows : Prop :=
  ∀ η : ℝ, 0 < η → ∀ Y : ℝ, ∃ Z : ℝ, max Y 1 ≤ Z ∧
    ∀ x ∈ Set.Icc Z (Z ^ (3 / 2 : ℝ)), ramp x ≤ x ^ (1 / 2 + η)

def normalizedRamp (t : ℝ) : ℝ := Real.exp (-t / 2) * ramp (Real.exp t)

/-- Changing variables preserves the one-sided window and removes exactly
the square-root factor of the original prime remainder. -/
theorem normalized_windows (h : SparsePrimeWindows) {η : ℝ} (hη : 0 < η) (Y₀ : ℝ) :
    ∃ Y ≥ Y₀, ∀ t ∈ Set.Icc Y (Y * (3 / 2)), normalizedRamp t ≤ Real.exp (η * t) := by
  obtain ⟨Z, hZ, hbound⟩ := h η hη (Real.exp Y₀)
  have hZY := (le_max_left _ _).trans hZ
  have hZpos : 0 < Z := (Real.exp_pos _).trans_le hZY
  refine ⟨Real.log Z, (Real.le_log_iff_exp_le hZpos).mpr hZY, ?_⟩
  intro t ht
  have hlow := Real.exp_le_exp.mpr ht.1
  rw [Real.exp_log hZpos] at hlow
  have hhigh := Real.exp_le_exp.mpr ht.2
  rw [Real.exp_mul, Real.exp_log hZpos] at hhigh
  calc
    normalizedRamp t ≤ Real.exp (-t / 2) * (Real.exp t) ^ (1 / 2 + η) :=
      mul_le_mul_of_nonneg_left (hbound _ ⟨hlow, hhigh⟩) (Real.exp_pos _).le
    _ = Real.exp (η * t) := by rw [← Real.exp_mul, ← Real.exp_add]; congr 1; ring

/-- The signed-moment step of (3)-(5), with the weight absorbed into the
measure. A one-sided estimate on the positive part and a lower bound on the
signed moment control the absolute mass with the factor two. -/
theorem absolute_mass_of_signed_moment {α : Type*} [MeasurableSpace α]
    (ν : Measure α) (H : α → ℝ) (hH : Integrable H ν)
    (hplus : Integrable (fun u => max (H u) 0) ν)
    {P M : ℝ} (hp : (∫ u, max (H u) 0 ∂ν) ≤ P)
    (hm : -M ≤ ∫ u, H u ∂ν) : (∫ u, |H u| ∂ν) ≤ 2 * P + M := by
  have hident : (fun u => |H u|) = fun u => 2 * max (H u) 0 - H u := by
    funext u
    rcases le_total 0 (H u) with hu | hu
    · rw [abs_of_nonneg hu, max_eq_left hu]
      ring
    · rw [abs_of_nonpos hu, max_eq_right hu]
      ring
  rw [show (∫ u, |H u| ∂ν) = ∫ u, 2 * max (H u) 0 - H u ∂ν by rw [hident],
    integral_sub (hplus.const_mul 2) hH, integral_const_mul]
  linarith

end HilbertPolya.Weil
