import HilbertPolya.FormLaws
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Integral.Bochner.Set

noncomputable section
open Complex Filter MeasureTheory Topology
open scoped ContDiff

namespace HilbertPolya.Weil

private theorem deflate_const_local {h : Signal} {x : ℝ} {c : ℂ}
    (hc : h =ᶠ[𝓝 x] fun _ => c) : deflate h x = c / 4 := by
  have hd := hc.deriv.deriv.self_of_nhds
  simp only [deriv_const', deriv_const] at hd
  simp [deflate, hd, hc.self_of_nhds]

private theorem narrow_test (r : ℝ) (hr : 0 < r) :
    ∃ v : tests, v.val 0 ≠ 0 ∧ ∀ u : ℝ, r < |u| → v.val u = 0 := by
  let b : ContDiffBump (0 : ℝ) :=
    { rIn := r / 2, rOut := r, rIn_pos := half_pos hr, rIn_lt_rOut := by linarith }
  let h : Signal := fun u => (b u : ℂ)
  have hv : deflate h ∈ tests := by
    apply Submodule.subset_span
    refine ⟨0, h, Complex.ofRealCLM.contDiff.comp b.contDiff,
      b.hasCompactSupport.comp_left (g := Complex.ofReal) Complex.ofReal_zero, ?_⟩
    funext u
    simp [translate]
  refine ⟨⟨deflate h, hv⟩, ?_, ?_⟩
  · have he : h =ᶠ[𝓝 0] fun _ => (1 : ℂ) := by
      filter_upwards [b.eventuallyEq_one] with u hu
      simp [h, show b u = 1 from hu]
    change deflate h 0 ≠ 0
    rw [deflate_const_local he]
    norm_num
  · intro u hu
    have he : h =ᶠ[𝓝 u] fun _ => (0 : ℂ) := by
      filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hu] with s hs
      have hb : b.rOut ≤ dist s 0 := by simpa [b, Real.dist_eq] using hs.le
      simp [h, b.zero_of_le_dist hb]
    simpa using deflate_const_local he

private theorem separated {v : Signal} {r : ℝ}
    (hv : ∀ u : ℝ, r < |u| → v u = 0) {u w : ℝ} (h : 2 * r < |u - w|) :
    v u * star (v w) = 0 := by
  by_cases hu : r < |u|
  · simp [hv _ hu]
  have hw : r < |w| := by
    have := norm_sub_le u w
    simp only [Real.norm_eq_abs] at this
    linarith
  simp [hv _ hw]

private theorem doublet (v : tests) {r a : ℝ} (ha : 2*r < a) (hr : 0 < r)
    (hv : ∀ u : ℝ, r < |u| → v.val u = 0) :
    let f := v + translateTest a v
    let E := ∫ u : ℝ, ‖v.val u‖ ^ 2
    correlation f.val f.val a = (E : ℂ) ∧ correlation f.val f.val (-a) = (E : ℂ) ∧
      ∀ w : ℝ, a + 2*r < |w| → correlation f.val f.val w = 0 := by
  let f := v + translateTest a v
  have hap : 0 < a := by linarith
  have hn (u : ℝ) : v.val u * star (v.val (u-a)) = 0 :=
    separated hv (by rw [show u - (u-a) = a by ring, abs_of_pos hap]; exact ha)
  have hnr (u : ℝ) : v.val (u-a) * star (v.val u) = 0 :=
    separated hv (by rw [show u-a-u = -a by ring, abs_neg, abs_of_pos hap]; exact ha)
  have hnn (u : ℝ) : v.val u * star (v.val (u-a-a)) = 0 :=
    separated hv (by rw [show u-(u-a-a) = 2*a by ring, abs_of_pos (by positivity)]; linarith)
  have hnnr (u : ℝ) : v.val (u-a-a) * star (v.val u) = 0 :=
    separated hv (by rw [show u-a-a-u = -(2*a) by ring, abs_neg, abs_of_pos (by positivity)]; linarith)
  have hplus : correlation f.val f.val a = (∫ u : ℝ, ‖v.val u‖ ^ 2 : ℝ) := by
    rw [correlation, ← integral_complex_ofReal]
    rw [← integral_sub_right_eq_self (fun u : ℝ => ((‖v.val u‖ ^ 2 : ℝ) : ℂ)) a]
    apply integral_congr_ae
    filter_upwards with u
    change (v.val u + v.val (u-a)) * star (v.val (u-a) + v.val (u-a-a)) = _
    simp only [star_add, add_mul, mul_add, hn u, hnn u, hn (u-a), zero_add, add_zero]
    simpa only [Complex.ofReal_pow, Complex.star_def] using Complex.mul_conj' (v.val (u-a))
  have hminus : correlation f.val f.val (-a) = (∫ u : ℝ, ‖v.val u‖ ^ 2 : ℝ) := by
    rw [correlation, ← integral_complex_ofReal]
    apply integral_congr_ae
    filter_upwards with u
    change (v.val u + v.val (u-a)) * star (v.val (u- -a) + v.val (u- -a-a)) = _
    rw [sub_neg_eq_add, add_sub_cancel_right]
    have h₁ := hnr (u+a)
    have h₂ := hnnr (u+a)
    simp only [add_sub_cancel_right] at h₁ h₂
    simp only [star_add, add_mul, mul_add, h₁, h₂, hnr u, zero_add, add_zero]
    simpa only [Complex.ofReal_pow, Complex.star_def] using Complex.mul_conj' (v.val u)
  refine ⟨hplus, hminus, ?_⟩
  have loc (u : ℝ) (hu : f.val u ≠ 0) : -r ≤ u ∧ u ≤ a+r := by
    by_contra! h
    by_cases hlow : u < -r
    · have h₁ : r < |u| := by rw [abs_of_neg (by linarith)]; linarith
      have h₂ : r < |u-a| := by rw [abs_of_neg (by linarith)]; linarith
      exact hu (by change v.val u + v.val (u-a) = 0; rw [hv _ h₁, hv _ h₂, add_zero])
    · have hb := h (le_of_not_gt hlow)
      have h₁ : r < |u| := by rw [abs_of_pos (by linarith)]; linarith
      have h₂ : r < |u-a| := by rw [abs_of_pos (by linarith)]; linarith
      exact hu (by change v.val u + v.val (u-a) = 0; rw [hv _ h₁, hv _ h₂, add_zero])
  intro w hw
  change correlation f.val f.val w = 0
  apply integral_eq_zero_of_ae
  filter_upwards with u
  by_cases h₁ : f.val u = 0
  · simp [h₁]
  by_cases h₂ : f.val (u-w) = 0
  · simp [h₂]
  obtain ⟨hu₁, hu₂⟩ := loc _ h₁
  obtain ⟨hv₁, hv₂⟩ := loc _ h₂
  exact False.elim ((not_lt_of_ge (abs_le.mpr ⟨by linarith, by linarith⟩)) hw)

private theorem positive_energy (v : tests) (hv : v.val 0 ≠ 0) :
    0 < ∫ u : ℝ, ‖v.val u‖ ^ 2 := by
  have hc : HasCompactSupport (fun u : ℝ => ‖v.val u‖ ^ 2) :=
    (test_regular v).2.comp_left (g := fun z : ℂ => ‖z‖ ^ 2) (by norm_num)
  exact Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero
    (f := fun u : ℝ => ‖v.val u‖ ^ 2) (μ := volume) (x := 0)
    ((test_regular v).1.continuous.norm.pow 2) hc
    (fun u => sq_nonneg ‖v.val u‖) (pow_ne_zero 2 (norm_ne_zero_iff.mpr hv))

/-- On this test the two orientations of the first prime jump have strictly
positive sum. Every other von Mangoldt term vanishes. -/
theorem exists_positive_prime_sum :
    ∃ f : tests, 0 < (∑' n, primeTerm f f n).re := by
  let a := Real.log 2
  have ha : 0 < a := Real.log_pos (by norm_num)
  have hab : a < Real.log 3 := Real.log_lt_log (by norm_num) (by norm_num)
  let r := min a (Real.log 3 - a) / 4
  have hm : 0 < min a (Real.log 3 - a) := lt_min ha (sub_pos.mpr hab)
  have hr : 0 < r := by dsimp [r]; positivity
  have hsmall : 2*r < a := by
    dsimp [r]; linarith [min_le_left a (Real.log 3-a)]
  have hnext : a + 2*r < Real.log 3 := by
    dsimp [r]; linarith [min_le_right a (Real.log 3-a)]
  obtain ⟨v, hv₀, hv⟩ := narrow_test r hr
  let f := v + translateTest a v
  let E := ∫ u : ℝ, ‖v.val u‖ ^ 2
  obtain ⟨hplus, hminus, hvan⟩ := doublet v hsmall hr hv
  change ∀ w : ℝ, a + 2*r < |w| → correlation f.val f.val w = 0 at hvan
  have he : 0 < E := positive_energy v hv₀
  have hs : ∑' n : ℕ, primeTerm f f n = primeTerm f f 2 := by
    apply tsum_eq_single 2
    intro n hn
    rcases n with _ | n
    · simp [primeTerm]
    rcases n with _ | n
    · simp [primeTerm]
    have hn₃ : (3 : ℝ) ≤ (n.succ.succ : ℕ) := by exact_mod_cast (show 3 ≤ n+2 by omega)
    have hlog := hnext.trans_le (Real.log_le_log (by norm_num) hn₃)
    have hw : a + 2*r < |Real.log (n.succ.succ : ℝ)| := by
      rw [abs_of_pos (by linarith)]
      exact hlog
    unfold primeTerm
    rw [hvan _ hw, hvan _ (by simpa using hw : a + 2*r < |-Real.log (n.succ.succ : ℝ)|),
      add_zero, mul_zero]
  have htwo : 0 < (primeTerm f f 2).re := by
    change 0 < (((ArithmeticFunction.vonMangoldt 2 / Real.sqrt (2 : ℕ) : ℝ) : ℂ) *
      (correlation f.val f.val (Real.log (2 : ℕ)) + correlation f.val f.val (-Real.log (2 : ℕ)))).re
    norm_cast
    change 0 < (((ArithmeticFunction.vonMangoldt 2 / Real.sqrt 2 : ℝ) : ℂ) *
      (correlation f.val f.val a + correlation f.val f.val (-a))).re
    rw [hplus, hminus, ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two]
    change 0 < (Real.log 2 / Real.sqrt 2) * (E+E) - 0 * _
    rw [zero_mul, sub_zero]
    exact mul_pos (div_pos ha (Real.sqrt_pos.2 (by norm_num))) (add_pos he he)
  exact ⟨f, by rw [hs]; exact htwo⟩

/-- A nonzero archimedean integral follows for the very same prime witness. -/
theorem exists_nonzero_archIntegral_of_positive (hp : Positive) :
    ∃ f : tests, (∫ ξ, archTerm f f ξ) ≠ 0 := by
  obtain ⟨f, hprime⟩ := exists_positive_prime_sum
  refine ⟨f, ?_⟩
  intro hzero
  have h := hp f
  rw [form_terms, hzero, zero_sub, Complex.neg_re] at h
  linarith

end HilbertPolya.Weil
