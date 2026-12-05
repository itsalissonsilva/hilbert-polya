import HilbertPolya.RampEulerPackets
import HilbertPolya.RampEulerCenter
import HilbertPolya.RampContinuation

noncomputable section
open Complex Filter MeasureTheory Set
open scoped Topology
namespace HilbertPolya.Weil

private def centerPacket (s : ℂ) (t : ℝ) : ℂ :=
  (1 + (Real.eulerMascheroniConstant : ℂ)) * exp (-(s-1)*t) - (t : ℂ)*exp (-(s-1)*t)

private theorem packet_decomposition (s : ℂ) (t : ℝ) :
    (∑' n, weightedRampPacket s n t) = rampIntegrand 0 s t - centerPacket s t := by
  simp only [weightedRampPacket, tsum_mul_right, ← Complex.ofReal_tsum, tsum_rampPacket]
  unfold rampIntegrand centerPacket normalizedRamp ramp
  simp only [pow_zero, mul_one, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_add,
    Complex.ofReal_one, Real.log_exp, Complex.ofReal_exp, Complex.ofReal_div, Complex.ofReal_neg,
    Complex.ofReal_ofNat]
  have h1 : exp (-(t : ℂ)/2) * exp (-(s-1/2)*t) = exp (-s*t) := by
    rw [← exp_add]; congr 1; ring
  have h2 : exp (t : ℂ) * exp (-s*t) = exp (-(s-1)*t) := by rw [← exp_add]; congr 1; ring
  rw [mul_right_comm (exp (-(t : ℂ)/2)) _ (exp (-(s-1/2)*t)), h1, ← h2]
  ring

private theorem weighted_zero_negative (s : ℂ) {t : ℝ} (ht : t ≤ 0) (n : ℕ) :
    weightedRampPacket s n t = 0 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [weightedRampPacket, rampPacket]
  · have hn1 : 1 ≤ (n : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
    have hx := (Real.exp_le_one_iff.mpr ht).trans hn1
    have hp : 0 < (n : ℝ) := by linarith
    simp [weightedRampPacket, rampPacket, max_eq_right (sub_nonpos.mpr ((div_le_one hp).mpr hx))]

theorem rampTransform_eq_logDerivativeRamp {s : ℂ} (hs : 1 < s.re) :
    rampTransform s = logDerivativeRamp s := by
  have hw : 0 < (s-1).re := by simpa using sub_pos.mpr hs
  have hW : IntegrableOn (fun t : ℝ => exp (-(s-1)*t)) (Ioi 0) :=
    integrableOn_exp_mul_complex_Ioi (by simpa using neg_lt_zero.mpr hw) _
  have hcenter : IntegrableOn (centerPacket s) (Ioi 0) :=
    (hW.const_mul _).sub (integrable_firstExpMoment hw)
  have hR : IntegrableOn (rampIntegrand 0 s) (Ioi 0) :=
    (integrable_rampIntegrand 0 hs).mono_set Ioi_subset_Ici_self
  have hmain := integral_sum_weightedRampPacket hs
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioi (0 : ℝ)) (fun t ht => by
    simp only [weighted_zero_negative s (le_of_not_gt ht), tsum_zero])] at hmain
  simp_rw [packet_decomposition] at hmain
  rw [integral_sub hR hcenter] at hmain
  have hc : (∫ t : ℝ in Ioi 0, centerPacket s t) =
      (1+(Real.eulerMascheroniConstant : ℂ))/(s-1) - 1/(s-1)^2 := by
    unfold centerPacket
    rw [integral_sub (hW.const_mul _) (integrable_firstExpMoment hw), integral_const_mul,
      integral_t_cexp hw, integral_exp_mul_complex_Ioi (by simpa using neg_lt_zero.mpr hw)]
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, neg_div_neg_eq, ← mul_div_assoc, mul_one]
  rw [hc] at hmain
  rw [rampTransform, integral_Ici_eq_integral_Ioi]
  unfold logDerivativeRamp
  rw [div_div, mul_comm (riemannZeta s) (s*(s-1))] at hmain
  linear_combination hmain

theorem regularizedRamp_eq_rampTransform_near :
    regularizedRamp =ᶠ[𝓝 (32 : ℂ)] rampTransform := by
  filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
    (show (1 : ℝ) < (32 : ℂ).re by norm_num)] with s hs
  have hn : s ≠ 0 := by rintro rfl; norm_num at hs
  have h1 : s ≠ 1 := by rintro rfl; norm_num at hs
  rw [rampTransform_eq_logDerivativeRamp hs]
  exact regularizedRamp_eq hn h1 (riemannZeta_ne_zero_of_one_lt_re hs)

theorem signedRampMoment_uniform_of_low_rectangle
    (hlow : ∀ s : ℂ, 1/2 ≤ s.re → s.re ≤ 1 → |s.im| < 6 → s ≠ 1 → riemannZeta s ≠ 0) :
    ∃ C : ℝ, ∀ j : ℕ, |signedRampMoment j| ≤ C :=
  signedRampMoment_uniform_of_continuation (regularizedRamp_disk hlow) regularizedRamp_eq_rampTransform_near

end HilbertPolya.Weil
