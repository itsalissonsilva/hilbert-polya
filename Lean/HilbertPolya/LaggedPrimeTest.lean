import HilbertPolya.GlobalCorrelation
import HilbertPolya.PoleMoments
import HilbertPolya.PrimeJumps
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.Deriv.Support

noncomputable section
open MeasureTheory Filter Set Complex
open scoped Topology ContDiff
namespace HilbertPolya.Weil

def lagTest (f : tests) (v : ℝ) : ℝ := (correlation f.val f.val v).re

theorem lagTest_regular (f : tests) :
    ContDiff ℝ ∞ (lagTest f) ∧ HasCompactSupport (lagTest f) := by
  let g := fun t : ℝ => star (f.val (-t))
  let L := ContinuousLinearMap.mul ℝ ℂ
  have F := test_regular f
  have hgs : HasCompactSupport g := (F.2.comp_homeomorph (Homeomorph.neg ℝ)).comp_left (star_zero ℂ)
  have hgc : Continuous g := (F.1.continuous.comp continuous_neg).star
  have hfun : correlation f.val f.val = convolution f.val g L volume := by
    funext v
    apply integral_congr_ae
    filter_upwards with u
    change f.val u * star (f.val (u-v)) = f.val u * star (f.val (-(v-u)))
    rw [neg_sub]
  have h : lagTest f = Complex.reCLM ∘ convolution f.val g L volume := by
    funext v
    change (correlation f.val f.val v).re = _
    rw [hfun]
    rfl
  rw [h]
  exact ⟨Complex.reCLM.contDiff.comp
      (F.2.contDiff_convolution_left L F.1 (hgc.integrable_of_hasCompactSupport hgs).locallyIntegrable),
    (F.2.convolution (L := L) (μ := volume) hgs).comp_left (map_zero Complex.reCLM)⟩

private theorem testOperator_sub (C : ℝ → ℝ) (T t : ℝ) :
    PrimeJumps.testOperator (fun x => C (x-T)) t = PrimeJumps.testOperator C (t-T) := by
  unfold PrimeJumps.testOperator
  rw [show deriv (fun x => C (x-T)) = (fun x => deriv C (x-T)) from
    funext (fun x => deriv_comp_sub_const (f := C) (x := x) (a := T)),
    deriv_comp_sub_const]

private def ExteriorJets (C : ℝ → ℝ) (R : ℝ) : Prop :=
  ∀ x : ℝ, R < |x| → C x = 0 ∧ deriv C x = 0 ∧ deriv (deriv C) x = 0

private theorem exterior_jets_radius {C : ℝ → ℝ} (hs : HasCompactSupport C) :
    ∃ R ≥ (0 : ℝ), ExteriorJets C R := by
  obtain ⟨R₀,hR₀⟩ := hs.isBounded.exists_norm_le
  let R := max R₀ 0
  have hR : 0 ≤ R := le_max_right _ _
  refine ⟨R,hR,?_⟩
  intro x hx
  have hx' : x ∉ tsupport C := fun h => hx.not_ge ((hR₀ x h).trans (le_max_left _ _))
  have hx'' : x ∉ tsupport (deriv C) := fun h => hx' (tsupport_deriv_subset (f := C) h)
  exact ⟨by by_contra h; exact hx' (subset_tsupport C h),
    deriv_of_notMem_tsupport hx', deriv_of_notMem_tsupport hx''⟩

private theorem test_operator_uniform {C : ℝ → ℝ} (hc : ContDiff ℝ ∞ C) (hs : HasCompactSupport C) :
    ∃ Q ≥ (0 : ℝ), ∀ t : ℝ, |PrimeJumps.testOperator C t| ≤ Q := by
  have hc' := (contDiff_infty_iff_deriv.mp hc).2
  have hd : Continuous (deriv (deriv C)) := (contDiff_infty_iff_deriv.mp hc').2.continuous
  obtain ⟨A,hA⟩ := (hs.isCompact_range hc.continuous).isBounded.exists_norm_le
  obtain ⟨B,hB⟩ := (hs.deriv.deriv.isCompact_range hd).isBounded.exists_norm_le
  have hq (t : ℝ) : |PrimeJumps.testOperator C t| ≤ B+A/4 := by
    have ha : |C t| ≤ A := hA _ ⟨t,rfl⟩
    have hb : |deriv (deriv C) t| ≤ B := hB _ ⟨t,rfl⟩
    have ht := norm_sub_le (deriv (deriv C) t) (C t/4)
    simp only [Real.norm_eq_abs,abs_div,abs_of_pos (show (0 : ℝ) < 4 by norm_num)] at ht
    unfold PrimeJumps.testOperator
    linarith only [ha,hb,ht]
  exact ⟨B+A/4,(abs_nonneg _).trans (hq 0),hq⟩

private theorem lag_weak_shift (f : tests) {R T : ℝ} (hR : 0 ≤ R) (hT : R < T)
    (hvan : ExteriorJets (lagTest f) R) :
    (∫ t in Icc (T-R) (T+R), normalizedRamp t * PrimeJumps.testOperator (lagTest f) (t-T)) =
    ∑ n ∈ Finset.Icc 1 ⌊Real.exp (T+R+1)⌋₊,
      ArithmeticFunction.vonMangoldt n / Real.sqrt n * lagTest f (Real.log n - T) := by
  let C := lagTest f
  have hc : ContDiff ℝ ∞ C := (lagTest_regular f).1
  change ExteriorJets C R at hvan
  let b := T+R+1
  let g := fun t : ℝ => C (t-T)
  have hb : 0 ≤ b := by dsimp [b]; linarith
  have ha0 : R < |0-T| := by rw [zero_sub,abs_neg,abs_of_nonneg (hR.trans hT.le)]; exact hT
  have hab : R < |b-T| := by linarith [le_abs_self (b-T),show b=T+R+1 from rfl]
  have hweak := PrimeJumps.normalizedRamp_weak hb (C := g)
    (hc.comp (contDiff_id.sub contDiff_const)) (hvan _ ha0).1
    (by simpa [g, deriv_comp_sub_const] using (hvan _ ha0).2.1) (hvan _ hab).1
    (by simpa [g, deriv_comp_sub_const] using (hvan _ hab).2.1)
  have hx (t : ℝ) (ht : t ∉ Ioc 0 b) : R < |t-T| := by
    by_cases h : 0 < t
    · have hh : b < t := lt_of_not_ge (fun hb' => ht ⟨h,hb'⟩)
      linarith [le_abs_self (t-T),show b=T+R+1 from rfl]
    · linarith [neg_le_abs (t-T)]
  have hpole : (∫ t in (0 : ℝ)..b, Real.exp (t/2)*g t) = 0 := by
    rw [intervalIntegral.integral_of_le hb,
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun t ht => mul_eq_zero_of_right _ (hvan _ (hx t ht)).1)]
    have hf : (fun t => Real.exp (t/2)*g t) =
        fun t => Real.exp (T/2) * ((fun v => C v * Real.exp (-(-1/2)*v)) (t-T)) := by
      funext t
      dsimp [g]
      rw [mul_left_comm, ← Real.exp_add]
      ring_nf
    rw [hf, integral_const_mul, integral_sub_right_eq_self
      (fun v : ℝ => C v * Real.exp (-(-1/2)*v)) T (μ := volume),
      show (∫ v : ℝ, C v * Real.exp (-(-1/2)*v)) = 0 from
        real_autocorrelation_pole f (-1/2) (by norm_num),mul_zero]
  rw [hpole,sub_zero,intervalIntegral.integral_of_le hb] at hweak
  have hv (t : ℝ) (hh : R < |t-T|) :
      normalizedRamp t * PrimeJumps.testOperator g t = 0 := by
    rw [show PrimeJumps.testOperator g t = _ from testOperator_sub C T t]
    simp [PrimeJumps.testOperator,(hvan _ hh).1,(hvan _ hh).2.2]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun t ht => hv t (hx t ht))] at hweak
  have hmain : (∫ t in Icc (T-R) (T+R), normalizedRamp t * PrimeJumps.testOperator (lagTest f) (t-T)) =
      ∫ t : ℝ, normalizedRamp t * PrimeJumps.testOperator g t := by
    simp_rw [show ∀ t, PrimeJumps.testOperator (lagTest f) (t-T) = PrimeJumps.testOperator g t from
        fun t => (testOperator_sub C T t).symm]
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro t ht
    apply hv
    by_contra! hh
    obtain ⟨h1,h2⟩ := abs_le.mp hh
    exact ht ⟨by linarith,by linarith⟩
  exact hmain.trans hweak

private theorem lag_real_tsum (f : tests) {R T : ℝ} (hR : 0 ≤ R) (hT : R < T)
    (hvan : ExteriorJets (lagTest f) R) :
    (∑' n, primeTerm (translateTest T f) f n).re =
      ∑ n ∈ Finset.Icc 1 ⌊Real.exp (T+R+1)⌋₊,
        ArithmeticFunction.vonMangoldt n / Real.sqrt n * lagTest f (Real.log n - T) := by
  let b := T+R+1
  let C := lagTest f
  change ExteriorJets C R at hvan
  let S := Finset.Icc 1 ⌊Real.exp b⌋₊
  have htsum : (∑' n, primeTerm (translateTest T f) f n).re =
      ∑' n, (primeTerm (translateTest T f) f n).re :=
    Complex.re_tsum (summable_of_hasFiniteSupport (primeTerm_finiteSupport _ _))
  rw [htsum,tsum_eq_sum (s := S)]
  · apply Finset.sum_congr rfl
    intro n hn
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast (Finset.mem_Icc.mp hn).1
    have hl := Real.log_nonneg hn'
    have hv' : R < |Real.log (n : ℝ)+T| := by linarith [le_abs_self (Real.log (n : ℝ)+T)]
    have heven : C (-Real.log (n : ℝ)+T) = C (Real.log (n : ℝ)-T) := by
      rw [show -Real.log (n : ℝ)+T = -(Real.log n-T) by ring]
      exact real_autocorrelation_even f _
    simp only [primeTerm,corr_shift_test,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      zero_mul,sub_zero,Complex.add_re]
    change _ * (C _ + C _) = _
    rw [(hvan _ hv').1,zero_add,heven]
  · intro n hn
    rcases n.eq_zero_or_pos with rfl | hn'
    · simp [primeTerm]
    have hn'' : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n from hn')
    have hg : ⌊Real.exp b⌋₊ < n := lt_of_not_ge (fun hh => hn (Finset.mem_Icc.mpr ⟨hn',hh⟩))
    have hx' : Real.exp b < n := Nat.lt_of_floor_lt hg
    have hl : b < Real.log (n : ℝ) :=
      (Real.lt_log_iff_exp_lt (lt_trans (Real.exp_pos _) hx')).mpr hx'
    have hp : R < |Real.log (n : ℝ)+T| := by linarith [Real.log_nonneg hn'',le_abs_self (Real.log (n : ℝ)+T)]
    have hm : R < |-Real.log (n : ℝ)+T| := by linarith [neg_le_abs (-Real.log (n : ℝ)+T),show b=T+R+1 from rfl]
    simp only [primeTerm,corr_shift_test,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      zero_mul,sub_zero,Complex.add_re]
    change _ * (C _ + C _) = 0
    rw [(hvan _ hp).1,(hvan _ hm).1,add_zero,mul_zero]

/-- The endpoint and missing exterior prime jumps disappear together. Both
real boundary jets and the far-lag term are controlled by the same radius. -/
theorem lagged_prime_jump_identity (f : tests) :
    ∃ R ≥ (0 : ℝ), ∃ Q ≥ (0 : ℝ), ∀ T : ℝ, R < T →
      (∑' n, primeTerm (translateTest T f) f n).re =
        ∫ t in Icc (T-R) (T+R), normalizedRamp t * PrimeJumps.testOperator (lagTest f) (t-T) ∧
      (∀ t : ℝ, |PrimeJumps.testOperator (lagTest f) t| ≤ Q) := by
  obtain ⟨hc,hs⟩ := lagTest_regular f
  obtain ⟨R,hR,hvan⟩ := exterior_jets_radius hs
  obtain ⟨Q,hQ,hb⟩ := test_operator_uniform hc hs
  exact ⟨R,hR,Q,hQ,fun _ hT =>
    ⟨(lag_real_tsum f hR hT hvan).trans (lag_weak_shift f hR hT hvan).symm,hb⟩⟩

end HilbertPolya.Weil
