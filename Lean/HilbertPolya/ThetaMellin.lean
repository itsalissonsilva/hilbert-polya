import HilbertPolya.ThetaPrimitive
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

noncomputable section
open Complex HurwitzZeta MeasureTheory Set
namespace HilbertPolya.Weil

private abbrev ker := (hurwitzEvenFEPair 0).f_modif

private theorem reflected_kernel {t : ℝ} (ht : t ≠ 0) :
    (Real.exp (t/2) : ℂ) * ker (Real.exp (2*t)) = 2 * thetaPrimitive |t| := by
  have hpos := Real.exp_pos (2*t)
  rcases lt_or_gt_of_ne ht with h | h
  · have hl : Real.exp (2*t) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have he : Real.exp (2*t) ^ (-(1/2:ℝ)) = Real.exp (-t) := by
      rw [← Real.exp_mul]; congr 1; ring
    rw [abs_of_neg h, thetaPrimitive_reflect]
    simp [WeakFEPair.f_modif, hurwitzEvenFEPair, hl, hpos, not_lt.mpr hl.le, he,
      thetaPrimitive, Real.sinh_eq]
    push_cast
    simp only [one_div] at he
    rw [he, Complex.ofReal_exp, Complex.ofReal_neg]
    have hh : Complex.exp ((t:ℂ)/2) * Complex.exp (-(t:ℂ)) = Complex.exp (-((t:ℂ)/2)) := by
      rw [← Complex.exp_add]; congr 1; ring
    linear_combination -hh
  · have hl : 1 < Real.exp (2*t) := Real.one_lt_exp_iff.mpr (by linarith)
    rw [abs_of_pos h]
    simp [WeakFEPair.f_modif, hurwitzEvenFEPair, hl, not_lt.mpr hl.le, thetaPrimitive]
    push_cast
    ring

/-- Exact bilateral transform of the reflected theta primitive. -/
theorem completedZeta₀_eq_thetaPrimitive (s : ℂ) :
    completedRiemannZeta₀ s =
      2 * ∫ t : ℝ, Complex.exp ((t:ℂ)*(s-1/2)) * thetaPrimitive |t| := by
  let w (x : ℝ) : ℂ := (x:ℂ)^(s/2-1) * ker x
  have i := Measure.integral_comp_mul_left (fun t : ℝ => Real.exp t • w (Real.exp t)) (2:ℝ)
  rw [integral_comp_exp] at i
  have hval : (∫ x in Ioi (0:ℝ), w x) = 2 * completedRiemannZeta₀ s := by
    change mellin ker (s/2) = 2 * (mellin ker (s/2) / 2)
    ring
  rw [hval] at i
  norm_num [Complex.real_smul] at i
  rw [show (1/2:ℂ)*(2*completedRiemannZeta₀ s) = completedRiemannZeta₀ s by ring] at i
  rw [← i, ← integral_const_mul]
  apply integral_congr_ae
  have hne : ∀ᵐ t : ℝ, t ≠ 0 := by
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (μ := volume) (0:ℝ))] with t ht
    exact ht
  filter_upwards [hne] with t ht
  have hx := Real.exp_pos (2*t)
  dsimp only [w]
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne'),
    ← Complex.ofReal_log hx.le, Real.log_exp]
  push_cast
  rw [← mul_assoc, ← Complex.exp_add]
  rw [show 2*(t:ℂ)+2*t*(s/2-1) = t*(s-1/2)+(t/2) by ring, Complex.exp_add]
  have hk := reflected_kernel ht
  rw [Complex.ofReal_exp] at hk
  push_cast at hk
  linear_combination Complex.exp ((t:ℂ)*(s-1/2)) * hk

end HilbertPolya.Weil
