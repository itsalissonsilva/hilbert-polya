import HilbertPolya.PrimeMoment
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Function.Floor

noncomputable section
open Complex Filter MeasureTheory Set
open scoped Topology

namespace HilbertPolya.Weil

theorem measurable_ramp : Measurable ramp := by
  let slope (N : ℕ) := ∑ n ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt n / (n : ℝ)
  let mass (N : ℕ) := ∑ n ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt n
  have hs := (measurable_of_countable slope).comp (Nat.measurable_floor (R := ℝ))
  have hm := (measurable_of_countable mass).comp (Nat.measurable_floor (R := ℝ))
  have h : ramp = fun x : ℝ => x * slope ⌊x⌋₊ - mass ⌊x⌋₊ -
      x * Real.log x + (1+Real.eulerMascheroniConstant)*x := by
    funext x
    unfold ramp slope mass
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    congr 2
    apply Finset.sum_congr rfl
    intro n _
    ring
  rw [h]
  exact (((measurable_id.mul hs).sub hm).sub (measurable_id.mul Real.measurable_log)).add
    (measurable_const.mul measurable_id)

theorem measurable_normalizedRamp : Measurable normalizedRamp :=
  (show Measurable (fun t : ℝ => Real.exp (-t/2)) by fun_prop).mul
    (measurable_ramp.comp Real.continuous_exp.measurable)

/-- Absolute moments of the logarithmic ramp on the prime half-plane.
The shift by 1/2 converts the previous normalization to the usual zeta variable. -/
def rampIntegrand (j : ℕ) (s : ℂ) (t : ℝ) : ℂ :=
  (normalizedRamp t : ℂ) * (-(t : ℂ))^j * exp (-(s - 1/2) * t)

def rampTransform (s : ℂ) := ∫ t in Ici (0 : ℝ), rampIntegrand 0 s t

private def rampMajorant (j : ℕ) (d t : ℝ) :=
  (t * (2+t) + |1+Real.eulerMascheroniConstant|) * t^j * Real.exp (-d*t)

private theorem integrable_rampMajorant (j : ℕ) {d : ℝ} (hd : 0 < d) :
    IntegrableOn (rampMajorant j d) (Ici 0) := by
  have hp (k : ℕ) : IntegrableOn (fun t : ℝ => t^k * Real.exp (-d*t)) (Ici 0) := by
    apply Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi
    simpa using (integrableOn_rpow_mul_exp_neg_mul_rpow (s := (k : ℝ)) (p := 1)
      (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by norm_num) hd)
  apply (((hp (j+1)).const_mul 2).add ((hp (j+2)).add
    ((hp j).const_mul |1+Real.eulerMascheroniConstant|))).congr
  filter_upwards with t
  unfold rampMajorant
  simp only [pow_succ, Pi.add_apply]
  ring

private theorem norm_rampIntegrand (j : ℕ) {s : ℂ} {d t : ℝ} (ht : 0 ≤ t)
    (hd : 1 + d ≤ s.re) : ‖rampIntegrand j s t‖ ≤ rampMajorant j d t := by
  have hh := normalizedRamp_global_bound ht
  have hP : 0 ≤ t*(2+t) + |1+Real.eulerMascheroniConstant| := by positivity
  simp only [rampIntegrand, norm_mul, norm_pow, norm_neg, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg ht, Complex.norm_exp, Complex.mul_re, Complex.neg_re, Complex.sub_re,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, Complex.div_ofNat_re, Complex.one_re]
  calc
    _ ≤ (Real.exp (t/2) * (t*(2+t)+|1+Real.eulerMascheroniConstant|)) *
        t^j * Real.exp (-(s.re-1/2)*t) := by gcongr
    _ = ((t*(2+t)+|1+Real.eulerMascheroniConstant|)*t^j) *
        Real.exp (t/2 + -(s.re-1/2)*t) := by rw [Real.exp_add]; ring
    _ ≤ _ := by
      unfold rampMajorant
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (mul_nonneg hP (pow_nonneg ht j))
      nlinarith [mul_nonneg (sub_nonneg.mpr hd) ht]

private theorem measurable_rampIntegrand (j : ℕ) (s : ℂ) : Measurable (rampIntegrand j s) :=
  ((Complex.continuous_ofReal.measurable.comp measurable_normalizedRamp).mul
    (show Measurable (fun t : ℝ => (-(t : ℂ))^j) by fun_prop)).mul (by fun_prop)

theorem integrable_rampIntegrand (j : ℕ) {s : ℂ} (hs : 1 < s.re) :
    IntegrableOn (rampIntegrand j s) (Ici 0) := by
  apply (integrable_rampMajorant j (d := s.re-1) (by linarith)).mono'
    (measurable_rampIntegrand j s).aestronglyMeasurable
  filter_upwards [ae_restrict_mem (measurableSet_Ici : MeasurableSet (Ici (0 : ℝ)))] with t ht
  exact norm_rampIntegrand j ht (by linarith)

private theorem moment_hasDerivAt (j : ℕ) {s : ℂ} (hs : 1 < s.re) :
    HasDerivAt (fun z => ∫ t in Ici (0 : ℝ), rampIntegrand j z t)
      (∫ t in Ici (0 : ℝ), rampIntegrand (j+1) s t) s := by
  let d := (s.re-1)/2
  have hd : 0 < d := by dsimp [d]; linarith
  let U : Set ℂ := {z | 1+d < z.re}
  have hu : U ∈ 𝓝 s := (isOpen_lt continuous_const Complex.continuous_re).mem_nhds
    (show 1+d < s.re by dsimp [d]; linarith)
  apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ici (0 : ℝ)))
    (F := rampIntegrand j) (F' := rampIntegrand (j+1)) (bound := rampMajorant (j+1) d) hu
    (Eventually.of_forall fun w => (measurable_rampIntegrand j w).aestronglyMeasurable)
    (integrable_rampIntegrand j hs) (measurable_rampIntegrand (j+1) s).aestronglyMeasurable
    ?_ (integrable_rampMajorant (j+1) hd) ?_).2
  · filter_upwards [ae_restrict_mem (measurableSet_Ici : MeasurableSet (Ici (0 : ℝ)))] with t ht
    exact fun w hw => norm_rampIntegrand _ ht (le_of_lt hw)
  · filter_upwards with t w _
    have hh := ((((hasDerivAt_id' w).sub_const (1/2)).neg.mul_const (t : ℂ)).cexp).const_mul
      ((normalizedRamp t : ℂ) * (-(t : ℂ))^j)
    convert hh using 1 <;> simp [rampIntegrand, pow_succ] <;> ring

theorem iteratedDeriv_rampTransform (j : ℕ) {s : ℂ} (hs : 1 < s.re) :
    iteratedDeriv j rampTransform s = ∫ t in Ici (0 : ℝ), rampIntegrand j s t := by
  induction j generalizing s with
  | zero => simp [rampTransform]
  | succ j ih =>
    rw [iteratedDeriv_succ]
    have he : iteratedDeriv j rampTransform =ᶠ[𝓝 s]
        (fun w => ∫ t in Ici (0 : ℝ), rampIntegrand j w t) := by
      filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs] with w hw
      exact ih hw
    exact he.deriv_eq.trans (moment_hasDerivAt j hs).deriv

/-- Identity (3) before applying Cauchy's estimate. -/
theorem signedRampMoment_derivative (j : ℕ) :
    |signedRampMoment j| = momentRate^(j+1)/j.factorial * ‖iteratedDeriv j rampTransform 32‖ := by
  let v := ∫ t in Ici (0 : ℝ), normalizedRamp t * t^j * Real.exp (-momentRate*t)
  have hm : signedRampMoment j = (momentRate^(j+1)/j.factorial) * v := by
    unfold signedRampMoment v
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun t => by ring)
  have hroot (t : ℝ) : exp (-((32 : ℂ) - 1/2) * t) = (Real.exp (-momentRate*t) : ℂ) := by
    rw [Complex.ofReal_exp, Complex.ofReal_mul, Complex.ofReal_neg]
    norm_num [momentRate]
  have hv : iteratedDeriv j rampTransform 32 = (-1 : ℂ)^j * (v : ℂ) := by
    rw [iteratedDeriv_rampTransform j (by norm_num), show (v : ℂ) =
      ∫ t in Ici (0 : ℝ), ((normalizedRamp t * t^j * Real.exp (-momentRate*t) : ℝ) : ℂ) by
        exact integral_complex_ofReal.symm]
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with t
    simp only [rampIntegrand, hroot, Complex.ofReal_mul, Complex.ofReal_pow]
    rw [show -(t : ℂ) = -1 * (t : ℂ) by ring, mul_pow]
    ring
  have hcoef : 0 ≤ momentRate^(j+1)/(j.factorial : ℝ) := by unfold momentRate; positivity
  rw [hm, hv, abs_mul, abs_of_nonneg hcoef, norm_mul, norm_pow]
  simp [Real.norm_eq_abs]

theorem signedRampMoment_uniform_of_continuation {F : ℂ → ℂ}
    (hF : DiffContOnCl ℂ F (Metric.ball 32 momentRate)) (hnear : F =ᶠ[𝓝 32] rampTransform) :
    ∃ C : ℝ, ∀ j : ℕ, |signedRampMoment j| ≤ C := by
  apply signedRampMoment_uniform hF
  intro j
  rw [hnear.iteratedDeriv_eq j]
  exact signedRampMoment_derivative j

end HilbertPolya.Weil
