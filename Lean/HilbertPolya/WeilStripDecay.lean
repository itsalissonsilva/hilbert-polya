import HilbertPolya.TestDerivative
import HilbertPolya.PoleMoments

noncomputable section
open Complex MeasureTheory
namespace HilbertPolya.Weil

/-- Integration by parts at arbitrary order, uniformly on a whole vertical
strip.  Only the compact support and smoothness of the actual test enter. -/
theorem laplace_strip_rapid (B : ℝ) (n : ℕ) (f : tests) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, |z.re| ≤ B →
      ‖z‖ ^ n * ‖laplace f.val z‖ ≤ C := by
  induction n generalizing f with
  | zero =>
    let E := fun u : ℝ => ‖f.val u‖ * Real.exp (B * |u|)
    have F := test_regular f
    have hE : Integrable E :=
      (F.1.continuous.norm.mul (by fun_prop)).integrable_of_hasCompactSupport F.2.norm.mul_right
    refine ⟨∫ u, E u, integral_nonneg (fun u => mul_nonneg (norm_nonneg _) (Real.exp_pos _).le), ?_⟩
    intro z hz
    rw [pow_zero, one_mul]
    apply (norm_integral_le_integral_norm _).trans
    apply integral_mono_of_nonneg (Filter.Eventually.of_forall (fun _ => norm_nonneg _)) hE
    filter_upwards with u
    change ‖f.val u * exp (-z * (u : ℂ))‖ ≤ ‖f.val u‖ * Real.exp (B * |u|)
    rw [norm_mul, Complex.norm_exp]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    apply Real.exp_le_exp.mpr
    calc
      _ ≤ |(-z * (u : ℂ)).re| := le_abs_self _
      _ = |z.re| * |u| := by simp [Complex.mul_re, abs_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hz (abs_nonneg _)
  | succ n ih =>
    let g : tests := ⟨deriv f.val, deriv_mem_tests f⟩
    obtain ⟨C, hC, h⟩ := ih g
    refine ⟨C, hC, fun z hz => ?_⟩
    have he : laplace g.val z = z * laplace f.val z :=
      laplace_deriv (test_regular f).1 (test_regular f).2 z
    rw [pow_succ, mul_assoc, ← norm_mul, ← he]
    exact h z hz

/-- The evenized mixed multiplier has the same stripwise rapid decay before
any assertion about the real parts of the zeros. -/
theorem multiplier_strip_rapid (B : ℝ) (n : ℕ) (f : tests) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, |z.re| ≤ B →
      ‖z‖ ^ n * ‖multiplier f.val z‖ ≤ C := by
  obtain ⟨A, hA, h⟩ := laplace_strip_rapid B n f
  obtain ⟨D, hD, h₀⟩ := laplace_strip_rapid B 0 f
  simp only [pow_zero, one_mul] at h₀
  refine ⟨A*D, mul_nonneg hA hD, fun z hz => ?_⟩
  let p := laplace f.val z * star (laplace f.val (-star z))
  let q := laplace f.val (-z) * star (laplace f.val (star z))
  have h₁ : ‖z‖^n * ‖p‖ ≤ A*D := by
    dsimp only [p]
    rw [norm_mul, norm_star, ← mul_assoc]
    exact mul_le_mul (h z hz) (h₀ _ (by simpa [Complex.star_def] using hz)) (norm_nonneg _) hA
  have h₂ : ‖z‖^n * ‖q‖ ≤ A*D := by
    dsimp only [q]
    rw [norm_mul, norm_star, ← mul_assoc, ← norm_neg z]
    exact mul_le_mul (h _ (by simpa using hz)) (h₀ _ (by simpa [Complex.star_def] using hz))
      (norm_nonneg _) hA
  change ‖z‖^n * ‖(p+q)/2‖ ≤ _
  rw [norm_div, Complex.norm_ofNat, ← mul_div_assoc, div_le_iff₀ (by norm_num : (0:ℝ)<2)]
  have H := mul_le_mul_of_nonneg_left (norm_add_le p q) (pow_nonneg (norm_nonneg z) n)
  linarith [show ‖z‖^n * (‖p‖+‖q‖) = ‖z‖^n * ‖p‖ + ‖z‖^n * ‖q‖ by ring]

end HilbertPolya.Weil
