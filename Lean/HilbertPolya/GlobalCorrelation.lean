import HilbertPolya.PrimeCutoff
import HilbertPolya.PrimeContinuity

/-! Global growth of the prime correlation from its defining arithmetic terms. -/
noncomputable section
open MeasureTheory Complex

namespace HilbertPolya.Weil

private theorem uniform_correlation_bound (f : tests) :
    ∃ M ≥ (0 : ℝ), ∀ v : ℝ, ‖correlation f.val f.val v‖ ≤ M := by
  obtain ⟨hc, hs⟩ := test_regular f
  obtain ⟨B, hB⟩ := (hs.isCompact_range hc.continuous).isBounded.exists_norm_le
  have hB0 := (norm_nonneg (f.val 0)).trans (hB _ ⟨0, rfl⟩)
  refine ⟨∫ x, ‖f.val x‖ * B, integral_nonneg (fun x => mul_nonneg (norm_nonneg _) hB0), ?_⟩
  intro v
  apply norm_integral_le_of_norm_le ((hc.continuous.integrable_of_hasCompactSupport hs).norm.mul_const B)
  filter_upwards with x
  rw [norm_mul, norm_star]
  exact mul_le_mul_of_nonneg_left (hB _ ⟨x-v, rfl⟩) (norm_nonneg _)

private theorem jump_weight_bound (n : ℕ) :
    ArithmeticFunction.vonMangoldt n / Real.sqrt n ≤ 2 := by
  rcases n.eq_zero_or_pos with rfl | hn
  · norm_num
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  apply (div_le_iff₀ (Real.sqrt_pos.mpr hn')).mpr
  have h := Real.log_le_self (Real.sqrt_nonneg (n : ℝ))
  rw [Real.log_sqrt hn'.le] at h
  linarith [ArithmeticFunction.vonMangoldt_le_log (n := n)]

/-- The actual prime correlation grows at most as exp |u| on both half-lines.
The archimedean integral is uniformly bounded along the translation orbit. -/
theorem exists_primeCorrelation_exp_abs (f : tests) :
    ∃ C ≥ (0 : ℝ), ∀ u : ℝ, |primeCorrelation f u| ≤ C * Real.exp |u| := by
  obtain ⟨M, hM, hc⟩ := uniform_correlation_bound f
  obtain ⟨R, hv⟩ := exists_correlation_radius f f
  let A : ℝ := ∫ ξ, ‖archTerm f f ξ‖
  have hA : 0 ≤ A := integral_nonneg (fun _ => norm_nonneg _)
  let C := A + 4*M*(Real.exp R + 1)
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro u
  have he := Real.one_le_exp (abs_nonneg u)
  have ha : ‖∫ ξ, archTerm (translateTest u f) f ξ‖ ≤ A := by
    apply (norm_integral_le_integral_norm _).trans_eq
    apply integral_congr_ae
    filter_upwards with ξ
    rw [arch_shift_phase]
    simp [Complex.norm_exp, Complex.mul_re, Complex.mul_im]
  let X := Real.exp (R + |u|)
  let N := ⌊X⌋₊ + 1
  have hN : (N : ℝ) ≤ X + 1 := by
    dsimp [N]
    push_cast
    exact add_le_add (Nat.floor_le (show 0 ≤ X from (Real.exp_pos _).le)) le_rfl
  have hs : ∑' n, primeTerm (translateTest u f) f n =
      ∑ n ∈ Finset.range N, primeTerm (translateTest u f) f n := by
    apply tsum_eq_sum
    intro n hn
    have hnf : ⌊X⌋₊ < n := by simpa [N, Nat.lt_succ_iff] using hn
    have hnx : X < n := Nat.lt_of_floor_lt hnf
    have hlog : R + |u| < Real.log n := (Real.lt_log_iff_exp_lt (lt_trans (Real.exp_pos _) hnx)).mpr hnx
    have hp : R < ‖Real.log (n : ℝ) + u‖ := by
      rw [Real.norm_eq_abs]
      linarith [le_abs_self (Real.log (n : ℝ) + u), neg_le_abs u]
    have hm : R < ‖-Real.log (n : ℝ) + u‖ := by
      rw [Real.norm_eq_abs]
      linarith [neg_le_abs (-Real.log (n : ℝ) + u), le_abs_self u]
    simp only [primeTerm, corr_shift_test, hv _ hp, hv _ hm, add_zero, mul_zero]
  have ht (n : ℕ) : ‖primeTerm (translateTest u f) f n‖ ≤ 4*M := by
    rw [primeTerm, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.sqrt_nonneg _))]
    simp only [corr_shift_test]
    calc
      _ ≤ 2 * (M+M) := mul_le_mul (jump_weight_bound n)
        ((norm_add_le _ _).trans (add_le_add (hc _) (hc _))) (norm_nonneg _) (by norm_num)
      _ = _ := by ring
  have hb : ‖∑' n, primeTerm (translateTest u f) f n‖ ≤ (X+1)*(4*M) := by
    rw [hs]
    calc
      _ ≤ ∑ n ∈ Finset.range N, ‖primeTerm (translateTest u f) f n‖ := norm_sum_le _ _
      _ ≤ ∑ _n ∈ Finset.range N, 4*M := Finset.sum_le_sum (fun n _ => ht n)
      _ = (N : ℝ) * (4*M) := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hN (by positivity)
  calc
    |primeCorrelation f u| ≤ ‖form (translateTest u f).val f.val‖ := Complex.abs_re_le_norm _
    _ ≤ A+(X+1)*(4*M) := by rw [form_terms]; exact (norm_sub_le _ _).trans (add_le_add ha hb)
    _ ≤ C * Real.exp |u| := by
      dsimp only [X, C]
      rw [Real.exp_add]
      nlinarith only [mul_nonneg hA (sub_nonneg.mpr he), mul_nonneg hM (sub_nonneg.mpr he)]

/-- The global bound in the normalization of the two crossing integrals. -/
theorem exists_primeCorrelation_global (f : tests) :
    ∃ C ≥ (0 : ℝ), ∀ u : ℝ, |primeCorrelation f u| ≤ C * Real.exp (2 * |u|) := by
  obtain ⟨C, hC, hf⟩ := exists_primeCorrelation_exp_abs f
  exact ⟨C, hC, fun u => (hf u).trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (by linarith [abs_nonneg u])) hC)⟩

end HilbertPolya.Weil
