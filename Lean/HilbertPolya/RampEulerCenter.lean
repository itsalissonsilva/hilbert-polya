import HilbertPolya.RampTransform
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

noncomputable section
open MeasureTheory Complex Set Filter
open scoped Topology
namespace HilbertPolya.Weil

private def firstExpMoment (s : ℂ) (t : ℝ) := exp (-s*t) * (-(t : ℂ))

private theorem firstExpMajorant {d : ℝ} (hd : 0 < d) :
    IntegrableOn (fun t : ℝ => t * Real.exp (-d*t)) (Ioi 0) := by
  simpa using (integrableOn_rpow_mul_exp_neg_mul_rpow (s := (1 : ℝ)) (p := 1)
    (by norm_num) (by norm_num) hd)

private theorem firstExp_bound {s : ℂ} {d t : ℝ} (ht : 0 ≤ t) (h : d ≤ s.re) :
    ‖firstExpMoment s t‖ ≤ t * Real.exp (-d*t) := by
  simp only [firstExpMoment, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg ht, Complex.norm_exp, Complex.mul_re, Complex.neg_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero]
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [mul_nonneg (sub_nonneg.mpr h) ht])) ht

theorem integrable_firstExpMoment {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (fun t : ℝ => (t : ℂ)*exp (-s*t)) (Ioi 0) := by
  apply (firstExpMajorant hs).mono' (Continuous.aestronglyMeasurable (by fun_prop))
  filter_upwards [ae_restrict_mem (measurableSet_Ioi : MeasurableSet (Ioi (0 : ℝ)))] with t ht
  simpa only [firstExpMoment, norm_mul, norm_neg, mul_comm (‖exp _‖)] using
    (firstExp_bound (s := s) ht.out.le le_rfl)

theorem integral_t_cexp {s : ℂ} (hs : 0 < s.re) :
    (∫ t : ℝ in Ioi 0, (t : ℂ) * exp (-s*t)) = 1/s^2 := by
  let d := s.re / 2
  let U := {w : ℂ | d < w.re}
  have hu : U ∈ 𝓝 s := (isOpen_lt continuous_const Complex.continuous_re).mem_nhds
    (show d < s.re from half_lt_self hs)
  have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioi (0 : ℝ))) (F := fun (w : ℂ) (t : ℝ) => exp (-w*t))
    (F' := firstExpMoment) (bound := fun t : ℝ => t * Real.exp (-d*t)) hu
    (Eventually.of_forall fun _ => Continuous.aestronglyMeasurable (by fun_prop))
    (integrableOn_exp_mul_complex_Ioi (a := -s) (by simpa using neg_lt_zero.mpr hs) 0)
    (Continuous.aestronglyMeasurable (show Continuous (firstExpMoment s) by unfold firstExpMoment; fun_prop))
    (by filter_upwards [ae_restrict_mem (measurableSet_Ioi : MeasurableSet (Ioi (0 : ℝ)))] with t ht
        exact fun w hw => firstExp_bound ht.out.le (le_of_lt hw))
    (firstExpMajorant (half_pos hs))
    (ae_of_all _ fun t w _ => by simpa [firstExpMoment] using
      (((hasDerivAt_id' w).neg.mul_const (t : ℂ)).cexp))
  have he : (fun w : ℂ => ∫ t : ℝ in Ioi 0, exp (-w*t)) =ᶠ[𝓝 s] (fun w => w⁻¹) := by
    filter_upwards [hu] with w hw
    have hw' : 0 < w.re := (half_pos hs).trans hw
    rw [integral_exp_mul_complex_Ioi (a := -w) (by simpa using neg_lt_zero.mpr hw')]
    simp
  have hn : s ≠ 0 := by rintro rfl; simp at hs
  have hk := (hd.2.congr_of_eventuallyEq he.symm).unique ((hasDerivAt_id' s).inv hn)
  have hcomm : firstExpMoment s = fun t : ℝ => -((t : ℂ)* exp (-s*t)) := by
    funext t
    unfold firstExpMoment
    ring
  rw [hcomm, integral_neg] at hk
  linear_combination -hk

end HilbertPolya.Weil
