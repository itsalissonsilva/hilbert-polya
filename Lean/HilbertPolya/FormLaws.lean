import HilbertPolya.WeilDilation
import HilbertPolya.TestFourier
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! The algebraic laws for the prime-side Weil form. -/
noncomputable section
open Filter MeasureTheory Complex
open scoped ComplexConjugate

namespace HilbertPolya.Weil

def archTerm (f g : tests) (ξ : ℝ) : ℂ :=
  (archWeight ξ : ℂ) * fourier g.val ξ * star (fourier f.val ξ) / (2 * (Real.pi : ℂ))

def primeTerm (f g : tests) (n : ℕ) : ℂ :=
  ((ArithmeticFunction.vonMangoldt n / Real.sqrt n : ℝ) : ℂ) *
    (correlation g.val f.val (Real.log n) + correlation g.val f.val (-Real.log n))

theorem form_terms (f g : tests) :
    form f.val g.val = (∫ ξ, archTerm f g ξ) - ∑' n, primeTerm f g n := rfl

/-- Mixed correlation vanishes outside the sum of the two support radii. -/
theorem exists_correlation_radius (f g : tests) :
    ∃ K : ℝ, ∀ v : ℝ, K < ‖v‖ → correlation g.val f.val v = 0 := by
  obtain ⟨R, hR⟩ := (test_regular f).2.isBounded.exists_norm_le
  obtain ⟨S, hS⟩ := (test_regular g).2.isBounded.exists_norm_le
  refine ⟨S + R, ?_⟩
  intro v hv
  have hz : (fun u : ℝ => g.val u * star (f.val (u - v))) = 0 := by
    funext u
    by_cases hg : g.val u = 0
    · simp [hg]
    by_cases hf : f.val (u - v) = 0
    · simp [hf]
    exfalso
    apply hv.not_ge
    calc
      ‖v‖ = ‖u - (u - v)‖ := by rw [sub_sub_cancel]
      _ ≤ ‖u‖ + ‖u - v‖ := norm_sub_le _ _
      _ ≤ S + R := add_le_add (hS u (subset_tsupport _ hg)) (hR _ (subset_tsupport _ hf))
  unfold correlation
  rw [hz]
  simp

/-- Both orientations of the prime-power jump have finite support in the sum. -/
theorem primeTerm_finiteSupport (f g : tests) : (Function.support (primeTerm f g)).Finite := by
  obtain ⟨K, vanish⟩ := exists_correlation_radius f g
  have ht : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨N, hN⟩ := eventually_atTop.mp (ht.eventually_gt_atTop K)
  apply (Finset.range N).finite_toSet.subset
  intro n hn
  change n ∈ Finset.range N
  by_contra h
  have hb := hN n (Nat.le_of_not_gt (fun hlt => h (Finset.mem_range.mpr hlt)))
  have hv : K < ‖Real.log (n : ℝ)‖ := lt_of_lt_of_le hb (le_abs_self _)
  apply hn
  simp [primeTerm, vanish _ hv, vanish _ (by simpa only [norm_neg] using hv :
    K < ‖-Real.log (n : ℝ)‖)]

private theorem corrIntegrable (g f : tests) (v : ℝ) :
    Integrable (fun u : ℝ => g.val u * star (f.val (u-v))) := by
  have hg := (test_regular g).1.continuous
  have hf := (test_regular f).1.continuous
  apply Continuous.integrable_of_hasCompactSupport (hg.mul ((hf.comp (continuous_id.sub continuous_const)).star))
  exact (test_regular g).2.mul_right

private theorem corrSwap (f g : Signal) (v : ℝ) :
    star (correlation f g v) = correlation g f (-v) := by
  change conj (∫ u : ℝ, f u * star (g (u-v))) = _
  rw [← integral_conj]
  calc
    _ = ∫ u : ℝ, (fun w => g w * star (f (w - (-v)))) (u-v) := by
      apply integral_congr_ae
      filter_upwards with u
      change star (f u * star (g (u-v))) = g (u-v) * star (f ((u-v) - (-v)))
      rw [star_mul, star_star, sub_neg_eq_add, sub_add_cancel]
    _ = _ := integral_sub_right_eq_self (fun w : ℝ => g w * star (f (w - (-v)))) v (μ := volume)

private theorem corrAdd (g f h : tests) (v : ℝ) :
    correlation g.val (f.val + h.val) v = correlation g.val f.val v + correlation g.val h.val v := by
  simp only [correlation, Pi.add_apply, star_add, mul_add]
  exact integral_add (corrIntegrable g f v) (corrIntegrable g h v)

private theorem corrSmul (g f : tests) (c : ℂ) (v : ℝ) :
    correlation g.val (c • f.val) v = star c * correlation g.val f.val v := by
  unfold correlation
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with u
  simp only [Pi.smul_apply, smul_eq_mul, star_mul]
  ring

theorem primeSwap (f g : tests) (n : ℕ) :
    star (primeTerm g f n) = primeTerm f g n := by
  simp [primeTerm, star_mul, star_add, corrSwap, add_comm, mul_comm]

theorem primeAdd (f g h : tests) (n : ℕ) :
    primeTerm (f + g) h n = primeTerm f h n + primeTerm g h n := by
  unfold primeTerm
  change _ * (correlation h.val (f.val + g.val) _ + correlation h.val (f.val + g.val) _) = _
  rw [corrAdd, corrAdd]
  ring

theorem primeSmul (f g : tests) (c : ℂ) (n : ℕ) :
    primeTerm (c • f) g n = star c * primeTerm f g n := by
  unfold primeTerm
  change _ * (correlation g.val (c • f.val) _ + correlation g.val (c • f.val) _) = _
  rw [corrSmul, corrSmul]
  ring

theorem archSwap (f g : tests) (ξ : ℝ) : star (archTerm g f ξ) = archTerm f g ξ := by
  simp [archTerm, mul_comm, mul_assoc]

private theorem archAdd (f g h : tests) (ξ : ℝ) :
    archTerm (f + g) h ξ = archTerm f h ξ + archTerm g h ξ := by
  have hf := (fourierAt ξ).map_add f g
  change fourier (f + g).val ξ = fourier f.val ξ + fourier g.val ξ at hf
  simp only [archTerm, hf, star_add]
  ring

private theorem archSmul (f g : tests) (c : ℂ) (ξ : ℝ) :
    archTerm (c • f) g ξ = star c * archTerm f g ξ := by
  have hf := (fourierAt ξ).map_smul c f
  change fourier (c • f).val ξ = c * fourier f.val ξ at hf
  simp only [archTerm, hf, star_mul]
  ring

/-- Absolute integrability of each actual archimedean integrand is enough
for all the form laws. The prime sums are finite unconditionally. -/
theorem formLaws_of_archIntegrable (h : ∀ f g : tests, Integrable (archTerm f g)) : FormLaws where
  hermitian f g := by
    rw [form_terms, form_terms, star_sub, tsum_star]
    congr 1
    · change conj (∫ ξ, archTerm g f ξ) = _
      rw [← integral_conj]
      exact integral_congr_ae (ae_of_all _ fun ξ => archSwap f g ξ)
    · exact tsum_congr (primeSwap f g)
  add_left f g w := by
    change form (f + g).val w.val = _
    rw [form_terms, form_terms, form_terms]
    simp_rw [archAdd, primeAdd]
    rw [integral_add (h f w) (h g w), (summable_of_hasFiniteSupport (primeTerm_finiteSupport f w)).tsum_add
      (summable_of_hasFiniteSupport (primeTerm_finiteSupport g w))]
    ring
  smul_left f g c := by
    change form (c • f).val g.val = _
    rw [form_terms, form_terms]
    simp_rw [archSmul, primeSmul]
    rw [integral_const_mul, tsum_mul_left]
    ring

end HilbertPolya.Weil
