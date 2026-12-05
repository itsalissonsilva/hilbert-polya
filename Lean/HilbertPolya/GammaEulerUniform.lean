import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section
open Complex MeasureTheory Filter Set
open scoped Topology
namespace HilbertPolya.Weil.GammaEuler

private def amplitude (n : ℕ) : ℝ → ℝ :=
  (Ioc (0 : ℝ) n).indicator fun x => (1-x/n)^n

private def gap (n : ℕ) (x : ℝ) := Real.exp (-x)-amplitude n x

private theorem ampl_meas (n : ℕ) : Measurable (amplitude n) :=
  Measurable.indicator (by fun_prop) measurableSet_Ioc

private theorem ampl_bounds (n : ℕ) {x : ℝ} (hx : 0 < x) :
    0 ≤ amplitude n x ∧ amplitude n x ≤ Real.exp (-x) := by
  by_cases hn : x ≤ (n : ℝ)
  · rw [amplitude,indicator_of_mem (show x ∈ Ioc (0 : ℝ) n from ⟨hx,hn⟩)]
    exact ⟨pow_nonneg (sub_nonneg.mpr (div_le_one_of_le₀ hn (Nat.cast_nonneg n))) n,
      Real.one_sub_div_pow_le_exp_neg hn⟩
  · rw [amplitude, indicator_of_notMem (show x ∉ Ioc (0 : ℝ) n from fun h => hn h.2)]
    exact ⟨le_rfl,(Real.exp_pos _).le⟩

private theorem approx_integrable (n : ℕ) {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (fun x : ℝ => (amplitude n x : ℂ) * (x : ℂ)^(s-1)) (Ioi 0) := by
  apply (Real.GammaIntegral_convergent hs).mono'
  · exact ((Complex.measurable_ofReal.comp (ampl_meas n)).mul
      (Complex.measurable_ofReal.pow measurable_const)).aestronglyMeasurable
  filter_upwards [ae_restrict_mem (measurableSet_Ioi : MeasurableSet (Ioi (0 : ℝ)))] with x hx
  change ‖(amplitude n x : ℂ)*(x : ℂ)^(s-1)‖ ≤ Real.exp (-x)*x^(s.re-1)
  rw [norm_mul,Complex.norm_of_nonneg (ampl_bounds n hx).1,
    norm_cpow_eq_rpow_re_of_pos hx,Complex.sub_re,Complex.one_re]
  exact mul_le_mul_of_nonneg_right (ampl_bounds n hx).2 (Real.rpow_nonneg hx.le _)

private theorem approx_integral {n : ℕ} (hn : n ≠ 0) {s : ℂ} (hs : 0 < s.re) :
    GammaSeq s n = ∫ x in Ioi (0 : ℝ), (amplitude n x : ℂ)*(x : ℂ)^(s-1) := by
  rw [GammaSeq_eq_approx_Gamma_integral hs hn, intervalIntegral.integral_of_le (Nat.cast_nonneg n)]
  have hfun : (fun x : ℝ => (amplitude n x : ℂ)*(x : ℂ)^(s-1)) =
      (Ioc (0 : ℝ) n).indicator (fun x : ℝ => ((1-x/n)^n : ℝ)*(x : ℂ)^(s-1)) := by
    funext x
    by_cases h : x ∈ Ioc (0 : ℝ) n <;> simp [amplitude,h]
  rw [hfun,integral_indicator measurableSet_Ioc,Measure.restrict_restrict_of_subset Ioc_subset_Ioi_self]

private theorem error_integral {n : ℕ} (hn : n ≠ 0) {s : ℂ} (hs : 0 < s.re) :
    Gamma s-GammaSeq s n = ∫ x in Ioi (0 : ℝ), (gap n x : ℂ)*(x : ℂ)^(s-1) := by
  rw [Gamma_eq_integral hs,GammaIntegral,approx_integral hn hs,
    ← integral_sub (GammaIntegral_convergent hs) (approx_integrable n hs)]
  apply integral_congr_ae
  filter_upwards with x
  simp [gap,sub_mul]

private theorem gap_integrable (n : ℕ) {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun x : ℝ => gap n x*x^(r-1)) (Ioi 0) := by
  apply (Real.GammaIntegral_convergent hr).mono'
  · exact (((Continuous.measurable (show Continuous (fun x : ℝ => Real.exp (-x)) by fun_prop)).sub
      (ampl_meas n)).mul (measurable_id.pow measurable_const)).aestronglyMeasurable
  filter_upwards [ae_restrict_mem (measurableSet_Ioi : MeasurableSet (Ioi (0 : ℝ)))] with x hx
  have h := ampl_bounds n hx
  have hl : 0 ≤ gap n x := sub_nonneg.mpr h.2
  change ‖gap n x*x^(r-1)‖ ≤ Real.exp (-x)*x^(r-1)
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hl (Real.rpow_nonneg hx.le _))]
  exact mul_le_mul_of_nonneg_right (sub_le_self _ h.1) (Real.rpow_nonneg hx.le _)

private theorem real_error {n : ℕ} (hn : n ≠ 0) {r : ℝ} (hr : 0 < r) :
    (∫ x in Ioi (0 : ℝ), gap n x*x^(r-1)) = (Gamma (r:ℂ)-GammaSeq (r:ℂ) n).re := by
  have he := error_integral hn (s := (r:ℂ)) hr
  have hf : (∫ x in Ioi (0 : ℝ), (gap n x : ℂ)*(x : ℂ)^((r:ℂ)-1)) =
      ∫ x in Ioi (0 : ℝ), ((gap n x*x^(r-1) : ℝ) : ℂ) := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    simp only [Complex.ofReal_mul,Complex.ofReal_cpow hx.le,Complex.ofReal_sub,Complex.ofReal_one]
  rw [he,hf,integral_complex_ofReal (μ := volume.restrict (Ioi 0)) (f := fun x : ℝ => gap n x*x^(r-1))]
  rfl

/-- A stripwise uniform error follows from two scalar Euler errors. The
positivity of the gap between the exact and truncated integral weights is
what allows the two endpoints to control every imaginary part. -/
theorem gammaSeq_error_le {a b : ℝ} (ha : 0 < a) {s : ℂ} (has : a ≤ s.re) (hsb : s.re ≤ b)
    {n : ℕ} (hn : n ≠ 0) :
    ‖Gamma s-GammaSeq s n‖ ≤
      (Gamma (a:ℂ)-GammaSeq (a:ℂ) n).re + (Gamma (b:ℂ)-GammaSeq (b:ℂ) n).re := by
  have hb := (ha.trans_le has).trans_le hsb
  rw [error_integral hn (ha.trans_le has),← real_error hn ha,← real_error hn hb,
    ← integral_add (gap_integrable n ha) (gap_integrable n hb)]
  apply norm_integral_le_of_norm_le ((gap_integrable n ha).add (gap_integrable n hb))
  filter_upwards [ae_restrict_mem (measurableSet_Ioi : MeasurableSet (Ioi (0 : ℝ)))] with x hx
  have hg : 0 ≤ gap n x := sub_nonneg.mpr (ampl_bounds n hx).2
  have hpow : x^(s.re-1) ≤ x^(a-1)+x^(b-1) := by
    rcases le_total x 1 with h | h
    · exact le_add_of_le_of_nonneg (Real.rpow_le_rpow_of_exponent_ge hx h (by linarith)) (Real.rpow_nonneg hx.le _)
    · exact le_add_of_nonneg_of_le (Real.rpow_nonneg hx.le _) (Real.rpow_le_rpow_of_exponent_le h (by linarith))
  change ‖(gap n x : ℂ)*(x : ℂ)^(s-1)‖ ≤ gap n x*x^(a-1)+gap n x*x^(b-1)
  rw [norm_mul,Complex.norm_of_nonneg hg,norm_cpow_eq_rpow_re_of_pos hx,Complex.sub_re,Complex.one_re,← mul_add]
  exact mul_le_mul_of_nonneg_left hpow hg

theorem gammaSeq_uniform_strip {a b : ℝ} (ha : 0 < a) :
    TendstoUniformlyOn (fun n s => GammaSeq s n) Gamma atTop {s : ℂ | a < s.re ∧ s.re < b} := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  have hf (x : ℝ) : Tendsto (fun n => (Gamma (x:ℂ)-GammaSeq (x:ℂ) n).re) atTop (𝓝 0) := by
    have hseq : Tendsto (fun n => Gamma (x:ℂ)-GammaSeq (x:ℂ) n) atTop (𝓝 (Gamma (x:ℂ)-Gamma (x:ℂ))) :=
      tendsto_const_nhds.sub (GammaSeq_tendsto_Gamma (x:ℂ))
    simpa only [Function.comp_def,sub_self,Complex.zero_re] using (Complex.continuous_re.tendsto _).comp hseq
  have he := ((hf a).add (hf b)).eventually_lt_const (by simpa using hε)
  filter_upwards [he,eventually_ne_atTop 0] with n hn hn' s hs
  rw [dist_eq_norm]
  exact (gammaSeq_error_le ha hs.1.le hs.2.le hn').trans_lt hn

end HilbertPolya.Weil.GammaEuler
