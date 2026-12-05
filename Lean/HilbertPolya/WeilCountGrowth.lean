import HilbertPolya.WeilRealMoment
import HilbertPolya.WeilZeroCount

noncomputable section
open Complex
namespace HilbertPolya.Weil

private theorem factorial_le_exp_sq (n : ℕ) : (n.factorial : ℝ) ≤ Real.exp ((n:ℝ)^2) := by
  calc
    _ ≤ (n:ℝ)^n := by exact_mod_cast Nat.factorial_le_pow n
    _ ≤ (Real.exp n)^n := pow_le_pow_left₀ (by positivity)
      (by linarith [Real.add_one_le_exp (n:ℝ)]) _
    _ = _ := by rw [← Real.exp_nat_mul]; congr 1; ring

/-- A deliberately coarse unconditional count is enough for every
compactly supported smooth Weil test. It counts both halves of the strip. -/
theorem xi_disk_count_quadratic : ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 0 < n →
    (xiDiskCount n : ℝ) ≤ C*((n:ℝ)+1)^2 := by
  let K := 6+2*baselMajorant
  have hK : 1 ≤ K := by dsimp [K]; linarith [baselMajorant_nonneg]
  have hKp : 0 < K := by linarith
  have hlogK := Real.log_nonneg hK
  have hlog2 := Real.log_pos (by norm_num : (1:ℝ)<2)
  refine ⟨(Real.log K + 7)/Real.log 2, by positivity, fun n hn => ?_⟩
  let Y := (completedRiemannZeta₀ (2+2*(n:ℂ))).re
  let D := (1+2*(n:ℝ))^2
  let E := Real.exp ((n:ℝ)^2)
  have hE : 1 ≤ E := Real.one_le_exp (by positivity)
  have hD : 1 ≤ D := by dsimp [D]; nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hDE : 1 ≤ D*E := one_le_mul_of_one_le_of_one_le hD hE
  have hY : Y ≤ 2 + E*baselMajorant :=
    (completedZeta₀_even_moment_bound n).trans (by
      linarith [mul_le_mul_of_nonneg_right (factorial_le_exp_sq n) baselMajorant_nonneg])
  have hu : 2 * (1 + D * Y) ≤ K * D * E := by
    have h₁ := mul_le_mul_of_nonneg_left hY (by linarith : 0 ≤ D)
    have h₂ : D ≤ D*E := le_mul_of_one_le_right (by linarith) hE
    dsimp [K]
    nlinarith only [h₁,h₂,hDE]
  have hz : 0 ≤ Y := (norm_nonneg _).trans (norm_completedZeta₀_le_real_moment
    (a := 2+2*(n:ℝ)) (by linarith [Nat.cast_nonneg (α := ℝ) n])
    (s := ((2+2*(n:ℝ):ℝ):ℂ)) (by rw [Complex.ofReal_re]; linarith [Nat.cast_nonneg (α := ℝ) n]) (by simp)) |>.trans_eq (by
        dsimp only [Y]; push_cast; rfl)
  have hlo := Real.log_le_log (by positivity : 0 < 2*(1+D*Y)) hu
  have hDp : D ≠ 0 := by linarith
  have hEp : E ≠ 0 := by linarith
  rw [Real.log_mul (mul_ne_zero hKp.ne' hDp) hEp, Real.log_mul hKp.ne' hDp] at hlo
  dsimp only [D, E] at hlo
  rw [Real.log_exp, Real.log_pow] at hlo
  have htest := xi_disk_count_le_theta (n:ℝ) (by exact_mod_cast hn)
  change (xiDiskCount (n:ℝ) : ℝ) ≤ Real.log (2*(1+D*Y))/Real.log 2 at htest
  rw [div_mul_eq_mul_div]
  apply htest.trans
  apply div_le_div_of_nonneg_right _ hlog2.le
  have hdlog := Real.log_le_sub_one_of_pos (by positivity : 0<1+2*(n:ℝ))
  have hsq : 1 ≤ ((n:ℝ)+1)^2 := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hKlog : Real.log K ≤ Real.log K * ((n:ℝ)+1)^2 := le_mul_of_one_le_right hlogK hsq
  dsimp only [D]
  calc
    _ ≤ Real.log K + 2*Real.log (1+2*(n:ℝ)) + (n:ℝ)^2 := by exact_mod_cast hlo
    _ ≤ Real.log K + 4*(n:ℝ) + (n:ℝ)^2 := by linarith only [hdlog]
    _ ≤ _ := by nlinarith only [hKlog, Nat.cast_nonneg (α := ℝ) n, sq_nonneg (n:ℝ)]

end HilbertPolya.Weil
