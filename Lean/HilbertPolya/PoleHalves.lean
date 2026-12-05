import HilbertPolya.VerticalInversion
import HilbertPolya.WeilPairing

noncomputable section
open Complex MeasureTheory Set
namespace HilbertPolya.Weil.CutoffEstimate

def causalPole (f : tests) (a t : ℝ) : ℝ :=
  Real.exp (-a*t) * ∫ v in Iic t, (correlation f.val f.val v).re * Real.exp (a*v)

private def corrC (f : tests) : Signal := fun t => ((correlation f.val f.val t).re : ℂ)
private def cone (a : ℝ) : Signal := (Ici (0 : ℝ)).indicator (fun t => (Real.exp (-a*t) : ℂ))

private theorem pole_weight_L1 (f : tests) (a : ℝ) :
    Integrable (fun v : ℝ => (correlation f.val f.val v).re * Real.exp (a*v)) := by
  have h := (integrable_real_autocorrelation_laplace f (-(a:ℂ))).re
  apply h.congr
  filter_upwards with v
  simp [← Complex.ofReal_mul, ← Complex.ofReal_exp]

/-- Opposite poles cancel after reflection, using exactly the two pole
moments of the original mixed test space. -/
theorem causalPole_reflection (f : tests) (a : ℝ) (ha : a^2 = 1/4) (t : ℝ) :
    causalPole f a t + causalPole f (-a) (-t) = 0 := by
  let h := fun v : ℝ => (correlation f.val f.val v).re * Real.exp (a*v)
  have htot : (∫ v, h v) = 0 := by
    simpa [h] using real_autocorrelation_pole f (-a) (by simpa using ha)
  have hsum := intervalIntegral.integral_Iic_add_Ioi (b := t)
    (pole_weight_L1 f a).integrableOn (pole_weight_L1 f a).integrableOn
  have hneg : (∫ v in Iic (-t), (correlation f.val f.val v).re * Real.exp (-a*v)) =
      ∫ v in Ioi t, h v := by
    rw [← neg_neg t, ← integral_comp_neg_Iic]
    simp only [neg_neg]
    apply setIntegral_congr_fun measurableSet_Iic
    intro v _
    simp [h,real_autocorrelation_even]
  rw [causalPole,causalPole,neg_neg,hneg, mul_neg, ← neg_mul, ← mul_add]
  change Real.exp (-a*t) * ((∫ v in Iic t, h v) + ∫ v in Ioi t, h v) = 0
  rw [hsum,htot,mul_zero]

theorem causalPole_lower_support (f : tests) : ∃ R : ℝ, ∀ a t : ℝ, t < -R → causalPole f a t = 0 := by
  obtain ⟨R,hR⟩ := exists_correlation_radius f f
  refine ⟨R,fun a t ht => ?_⟩
  have he : (∫ v in Iic t, (correlation f.val f.val v).re * Real.exp (a*v)) = 0 := by
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro v hv
    have hv' : v ≤ t := hv
    have hd : R < ‖v‖ := by rw [Real.norm_eq_abs]; linarith [neg_le_abs v]
    simp [hR _ hd]
  simp [causalPole,he]

private theorem cone_transform (a : ℝ) (z : ℂ) (hz : 0 < a+z.re) :
    Integrable (damp (cone a) z) ∧ laplace (cone a) z = 1/(a+z) := by
  have he : damp (cone a) z = (Ici (0 : ℝ)).indicator (fun t : ℝ => exp (-((a:ℂ)+z)*t)) := by
    funext t
    by_cases ht : 0 ≤ t
    · simp only [damp,cone,Set.indicator_of_mem (show t ∈ Ici (0:ℝ) from ht),Complex.ofReal_exp,
        Complex.ofReal_mul,Complex.ofReal_neg,←Complex.exp_add]
      congr 1
      ring
    · simp [damp,cone,ht]
  have hr : (-((a:ℂ)+z)).re < 0 := by simpa using (neg_lt_zero.mpr hz)
  constructor
  · rw [he]
    apply (integrable_indicator_iff measurableSet_Ici).mpr
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    exact integrableOn_exp_mul_complex_Ioi hr 0
  · change (∫ u, damp (cone a) z u) = _
    rw [he,integral_indicator measurableSet_Ici,integral_Ici_eq_integral_Ioi,integral_exp_mul_complex_Ioi hr]
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, neg_div_neg_eq, one_div]

private theorem causalPole_convolution (f : tests) (a : ℝ) :
    (fun t : ℝ => (causalPole f a t : ℂ)) = signalConv (corrC f) (cone a) := by
  funext t
  change ((Real.exp (-a*t) * ∫ v in Iic t, (correlation f.val f.val v).re * Real.exp (a*v) : ℝ) : ℂ) =
    ∫ v : ℝ, corrC f v * cone a (t-v)
  have hc : ((∫ v in Iic t, (correlation f.val f.val v).re * Real.exp (a*v) : ℝ) : ℂ) =
       ∫ v in Iic t, (((correlation f.val f.val v).re * Real.exp (a*v) : ℝ) : ℂ) := integral_complex_ofReal.symm
  rw [Complex.ofReal_mul,hc,← integral_const_mul,← integral_indicator measurableSet_Iic]
  apply integral_congr_ae
  filter_upwards with v
  by_cases hv : v ≤ t
  · simp only [Set.indicator_of_mem (show v ∈ Iic t from hv),cone,
      Set.indicator_of_mem (show t-v ∈ Ici (0:ℝ) from sub_nonneg.mpr hv),corrC,Complex.ofReal_mul]
    rw [show -a*(t-v) = -a*t+a*v by ring,Real.exp_add,Complex.ofReal_mul]
    ring
  · simp [Set.indicator,cone,hv,not_le.mpr (sub_neg.mpr (lt_of_not_ge hv))]

theorem causalPole_transform (f : tests) (a : ℝ) (z : ℂ) (hz : 0 < a+z.re) :
    Integrable (damp (fun t : ℝ => (causalPole f a t : ℂ)) z) ∧
    laplace (fun t : ℝ => (causalPole f a t : ℂ)) z = multiplier f.val z/(a+z) := by
  rw [causalPole_convolution]
  have hC : Integrable (damp (corrC f) z) := integrable_real_autocorrelation_laplace f z
  obtain ⟨hI,hZ⟩ := cone_transform a z hz
  obtain ⟨hI',hV⟩ := laplace_convolution _ _ z hC hI
  refine ⟨hI',?_⟩
  rw [hV,show laplace (corrC f) z = multiplier f.val z from laplace_real_autocorrelation f z,hZ]
  ring

/-- The two polynomial factors of the completed zeta function. -/
def polePair (f : tests) : Signal := fun t =>
  (causalPole f (1/2) t : ℂ) + (causalPole f (-(1/2)) t : ℂ)

theorem polePair_reflection (f : tests) (t : ℝ) : polePair f t + polePair f (-t) = 0 := by
  have h := causalPole_reflection f (1/2) (by norm_num) t
  have h' := causalPole_reflection f (1/2) (by norm_num) (-t)
  rw [neg_neg] at h'
  unfold polePair
  exact_mod_cast (by linarith : causalPole f (1/2) t + causalPole f (-(1/2)) t +
    (causalPole f (1/2) (-t) + causalPole f (-(1/2)) (-t)) = 0)

theorem polePair_lower_support (f : tests) : ∃ R : ℝ, ∀ t : ℝ, t < -R → polePair f t = 0 := by
  obtain ⟨R, hR⟩ := causalPole_lower_support f
  exact ⟨R, fun t ht => by simp [polePair, hR _ _ ht]⟩

theorem polePair_transform (f : tests) (z : ℂ) (hz : 1/2 < z.re) :
    Integrable (damp (polePair f) z) ∧ laplace (polePair f) z =
      multiplier f.val z * (1/(z+1/2) + 1/(z-1/2)) := by
  obtain ⟨hPlus, eqPlus⟩ := causalPole_transform f (1/2) z (by linarith)
  obtain ⟨hMinus, eqMinus⟩ := causalPole_transform f (-(1/2)) z (by linarith)
  have hsum : damp (polePair f) z = damp (fun t => (causalPole f (1/2) t : ℂ)) z +
      damp (fun t => (causalPole f (-(1/2)) t : ℂ)) z := by
    funext t
    simp [polePair, damp, add_mul]
  refine ⟨hsum ▸ hPlus.add hMinus, ?_⟩
  change (∫ t, damp (polePair f) z t) = _
  rw [hsum]
  simp only [Pi.add_apply]
  rw [integral_add hPlus hMinus]
  change laplace _ z + laplace _ z = _
  rw [eqPlus, eqMinus]
  push_cast
  rw [add_comm (1/2 : ℂ) z, show -(1/2 : ℂ)+z = z-1/2 by ring]
  ring

end HilbertPolya.Weil.CutoffEstimate
