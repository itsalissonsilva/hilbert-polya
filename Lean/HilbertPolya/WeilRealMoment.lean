import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section
open Complex
namespace HilbertPolya.Weil

def baselMajorant : ℝ := ∑' m : ℕ, 1/(m:ℝ)^2

theorem baselMajorant_nonneg : 0 ≤ baselMajorant := tsum_nonneg fun _ => by positivity

private theorem zeta_nat_bound (k : ℕ) (hk : 1 < k) : ‖riemannZeta k‖ ≤ baselMajorant := by
  have summ (p : ℕ) (hp : 1 < p) : Summable (fun m : ℕ => 1/(m:ℝ)^p) :=
    Real.summable_one_div_nat_pow.mpr hp
  have hnorm (p m : ℕ) : ‖1/(m:ℂ)^p‖ = 1/(m:ℝ)^p := by simp
  have hk' : Summable (fun m : ℕ => ‖1/(m:ℂ)^k‖) := by simpa only [hnorm] using summ k hk
  rw [zeta_nat_eq_tsum_of_gt_one hk]
  apply (norm_tsum_le_tsum_norm hk').trans
  simp_rw [hnorm]
  apply (summ k hk).tsum_mono (summ 2 (by norm_num))
  intro m
  rcases m with _ | m
  · simp [Nat.ne_of_gt (lt_trans Nat.zero_lt_one hk)]
  · apply one_div_pow_le_one_div_pow_of_le (by simp)
    omega

/-- A factorial bound at the right endpoint of the symmetric theta strip.
It uses the Dirichlet series in its domain of absolute convergence. -/
theorem completedZeta₀_even_moment_bound (n : ℕ) :
    (completedRiemannZeta₀ (2+2*(n:ℂ))).re ≤ 2 + n.factorial * baselMajorant := by
  let a : ℂ := 2+2*n
  have hs : a = ((2+2*n:ℕ):ℂ) := by push_cast; rfl
  have haz : a ≠ 0 := by rw [hs]; exact_mod_cast (by omega : 2+2*n ≠ 0)
  have hγ : ‖Gammaℝ a‖ ≤ n.factorial := by
    rw [Gammaℝ_def, neg_div, show a / 2 = (n:ℂ)+1 by dsimp [a]; ring,
      Gamma_nat_eq_factorial, norm_mul, Complex.cpow_neg, ← Nat.cast_add_one, Complex.cpow_natCast,
      norm_inv, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos,
      Complex.norm_natCast]
    apply mul_le_of_le_one_left (by positivity)
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith [Real.pi_gt_three]))
  have hζ : ‖riemannZeta a‖ ≤ baselMajorant := by rw [hs]; exact zeta_nat_bound _ (by omega)
  have hΛ : completedRiemannZeta a = riemannZeta a * Gammaℝ a := by
    apply Eq.symm
    rw [riemannZeta_def_of_ne_zero haz, div_mul_cancel₀ _]
    apply Gammaℝ_ne_zero_of_re_pos
    dsimp [a]; simp [Complex.add_re, Complex.mul_re]; positivity
  have haR : ‖a‖ = 2+2*(n:ℝ) := by rw [hs, Complex.norm_natCast]; push_cast; rfl
  have hmR : ‖1-a‖ = 1+2*(n:ℝ) := by
    rw [show 1-a = -(((1+2*n:ℕ):ℂ)) by dsimp [a]; push_cast; ring, norm_neg, Complex.norm_natCast]
    push_cast; rfl
  have hsmall₁ : ‖1/a‖ ≤ 1 := by
    rw [norm_div, norm_one, haR, one_div]
    exact inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hsmall₂ : ‖1/(1-a)‖ ≤ 1 := by
    rw [norm_div, norm_one, hmR, one_div]
    exact inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have he : completedRiemannZeta₀ a = riemannZeta a * Gammaℝ a + 1/a + 1/(1-a) := by
    rw [← hΛ, completedRiemannZeta_eq]; ring
  change (completedRiemannZeta₀ a).re ≤ _
  have hlarge := mul_le_mul hζ hγ (norm_nonneg _) baselMajorant_nonneg
  rw [he]
  apply (Complex.re_le_norm _).trans
  calc
    _ ≤ ‖riemannZeta a * Gammaℝ a + 1/a‖ + ‖1/(1-a)‖ := norm_add_le _ _
    _ ≤ ‖riemannZeta a * Gammaℝ a‖ + ‖1/a‖ + ‖1/(1-a)‖ := by linarith [norm_add_le (riemannZeta a * Gammaℝ a) (1/a)]
    _ ≤ _ := by rw [norm_mul]; linarith [mul_comm baselMajorant (n.factorial:ℝ)]

end HilbertPolya.Weil
