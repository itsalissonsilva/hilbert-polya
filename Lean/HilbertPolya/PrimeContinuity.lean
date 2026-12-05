import HilbertPolya.FormLaws

/-! Strong continuity of translation from the arithmetic formula for the Weil form. -/
noncomputable section
open Filter Complex MeasureTheory
open scoped Topology

namespace HilbertPolya.Weil

private theorem continuous_corr (g f : tests) : Continuous (correlation g.val f.val) := by
  obtain ⟨hfc, hfs⟩ := test_regular f
  obtain ⟨hgc, hgs⟩ := test_regular g
  obtain ⟨M, hM⟩ := (hfs.isCompact_range hfc.continuous).isBounded.exists_norm_le
  apply continuous_of_dominated (bound := fun u => ‖g.val u‖ * M)
  · intro t
    exact (hgc.continuous.mul ((hfc.continuous.comp (continuous_id.sub continuous_const)).star)).aestronglyMeasurable
  · intro t
    filter_upwards with u
    rw [norm_mul, norm_star]
    exact mul_le_mul_of_nonneg_left (hM _ ⟨u - t, rfl⟩) (norm_nonneg _)
  · exact (hgc.continuous.integrable_of_hasCompactSupport hgs).norm.mul_const M
  · filter_upwards with u
    exact continuous_const.mul ((hfc.continuous.comp (continuous_const.sub continuous_id)).star)

theorem corr_shift_test (f g : tests) (v t : ℝ) :
    correlation g.val (translateTest t f).val v = correlation g.val f.val (v+t) := by
  unfold correlation
  apply integral_congr_ae
  filter_upwards with u
  change _ * star (f.val ((u - v) - t)) = _ * star (f.val (u - (v+t)))
  rw [sub_add_eq_sub_sub]

private theorem continuous_primeSum (f g : tests) :
    Continuous (fun t => ∑' n, primeTerm (translateTest t f) g n) := by
  have hterm (n : ℕ) : Continuous (fun t => primeTerm (translateTest t f) g n) := by
    simp only [primeTerm, corr_shift_test]
    exact continuous_const.mul (((continuous_corr g f).comp (continuous_const.add continuous_id)).add
      ((continuous_corr g f).comp (continuous_const.add continuous_id)))
  obtain ⟨K, vanish⟩ := exists_correlation_radius f g
  apply continuous_iff_continuousAt.mpr
  intro s
  have ht : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨N, hN⟩ := eventually_atTop.mp (ht.eventually_gt_atTop (K + ‖s‖ + 1))
  apply (continuous_finsetSum (Finset.range N) (fun n _ => hterm n)).continuousAt.congr_of_eventuallyEq
  filter_upwards [(continuous_norm.tendsto s).eventually_lt_const (lt_add_one ‖s‖)] with t ht
  apply tsum_eq_sum
  intro n hn
  have hlarge := hN n (Nat.le_of_not_gt (fun hlt => hn (Finset.mem_range.mpr hlt)))
  have ht' := abs_lt.mp (show |t| < ‖s‖ + 1 from ht)
  have hplus : K < ‖Real.log (n : ℝ) + t‖ := by
    rw [Real.norm_eq_abs]
    linarith [le_abs_self (Real.log (n : ℝ) + t)]
  have hminus : K < ‖-Real.log (n : ℝ) + t‖ := by
    rw [Real.norm_eq_abs]
    linarith [neg_le_abs (-Real.log (n : ℝ) + t)]
  simp only [primeTerm, corr_shift_test, vanish _ hplus, vanish _ hminus, add_zero, mul_zero]

theorem arch_shift_phase (f g : tests) (t ξ : ℝ) : archTerm (translateTest t f) g ξ =
      archTerm f g ξ * star (exp (-I * (ξ : ℂ) * t)) := by
  change _ * _ * star (fourier (translate t f.val) ξ) / _ = _
  rw [fourier_translate, star_mul]
  unfold archTerm
  ring

private theorem continuous_archIntegral (f g : tests) (h : Integrable (archTerm f g)) :
    Continuous (fun t => ∫ ξ, archTerm (translateTest t f) g ξ) := by
  simp_rw [arch_shift_phase]
  apply continuous_of_dominated (bound := fun ξ => ‖archTerm f g ξ‖)
  · intro t
    exact h.aestronglyMeasurable.mul (Continuous.aestronglyMeasurable (by fun_prop))
  · intro t
    filter_upwards with ξ
    simp [norm_mul, Complex.norm_exp, Complex.mul_re, Complex.mul_im]
  · exact h.norm
  · filter_upwards with ξ
    fun_prop

/-- Mixed continuity holds for the prime form before introducing an inner product
or a spectral representation. -/
theorem continuous_form_shift (f g : tests) (h : Integrable (archTerm f g)) :
    Continuous (fun t => form (translateTest t f).val g.val) := by
  simp only [form_terms]
  exact (continuous_archIntegral f g h).sub (continuous_primeSum f g)

/-- For the totalized Bochner formula, continuity holds even before proving
the archimedean products integrable. Translation multiplies each product
by a unit phase, so integrability is constant along the entire orbit. -/
theorem continuous_mixed_translate (f g : tests) :
    Continuous (fun t => form (translateTest t f).val g.val) := by
  by_cases h : Integrable (archTerm f g)
  · exact continuous_form_shift f g h
  have hall (t : ℝ) : ¬ Integrable (archTerm (translateTest t f) g) := by
    intro hi
    apply h
    let phase (ξ : ℝ) := exp (-I * (ξ : ℂ) * t)
    have hnorm (ξ : ℝ) : ‖phase ξ‖ = 1 := by
      simp [phase, Complex.norm_exp, Complex.mul_re, Complex.mul_im]
    have hh := hi.mul_bdd (show AEStronglyMeasurable phase volume from
      (show Continuous phase by dsimp [phase]; fun_prop).aestronglyMeasurable)
      (ae_of_all _ fun ξ => (hnorm ξ).le)
    apply hh.congr
    filter_upwards with ξ
    rw [arch_shift_phase]
    change _ * star (phase ξ) * phase ξ = _
    rw [mul_assoc, mul_comm (star (phase ξ)), Complex.star_def, Complex.mul_conj', hnorm]
    simp
  simp only [form_terms, integral_undef (hall _), zero_sub]
  exact (continuous_primeSum f g).neg

/-- Strong continuity in the Weil seminorm follows directly from the compact
prime correlations and the integrability of the weighted Fourier products. -/
theorem continuous_test_orbit [FormLaws] [Fact Positive]
    (h : ∀ f g : tests, Integrable (archTerm f g)) (f : TestVector) :
    Continuous (fun t : ℝ => shift t f) := by
  apply continuous_iff_continuousAt.mpr
  intro s
  have hc := continuous_form_shift (asTest f) (asTest (shift s f)) (h _ _)
  have hi : Continuous (fun t : ℝ => (inner ℂ (shift t f) (shift s f)).re) :=
    Complex.continuous_re.comp hc
  have hsq : Continuous (fun t : ℝ => ‖shift t f - shift s f‖ ^ 2) := by
    simp only [norm_sub_sq (𝕜 := ℂ), translateTest_norm]
    exact (continuous_const.sub (continuous_const.mul hi)).add continuous_const
  have hnorm := Real.continuous_sqrt.comp hsq
  have hdist : Continuous (fun t : ℝ => ‖shift t f - shift s f‖) := by
    simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using hnorm
  apply tendsto_iff_dist_tendsto_zero.mpr
  simpa [dist_eq_norm] using hdist.tendsto s

end HilbertPolya.Weil
