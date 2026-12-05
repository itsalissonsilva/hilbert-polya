import HilbertPolya.EntireTransforms
import HilbertPolya.WeilStripDecay
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.Convex

noncomputable section
open Complex Metric Set
namespace HilbertPolya.Weil

private theorem re_pair_lower (a b : ℂ) :
    -(‖a-b‖ ^ 2) / 2 ≤ (a * star b).re := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  nlinarith [sq_nonneg a.re, sq_nonneg a.im, sq_nonneg b.re, sq_nonneg b.im]

/-- The real part of the mixed-test multiplier loses at most quadratically
with the horizontal displacement from the imaginary axis, uniformly in height. -/
theorem multiplier_quadratic_lower (f : tests) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ z : ℂ, |z.re| ≤ 1 →
      -(K * z.re ^ 2) ≤ (multiplier f.val z).re := by
  obtain ⟨A, hA, hstrip⟩ := laplace_strip_rapid 2 0 f
  simp only [pow_zero, one_mul] at hstrip
  let F := laplace f.val
  have hd : Differentiable ℂ F := differentiable_laplace_compact (test_regular f).2
  let S : Set ℂ := {w : ℂ | -1 ≤ w.re} ∩ {w : ℂ | w.re ≤ 1}
  have hS : Convex ℝ S :=
    (convex_halfSpace_re_ge _).inter (convex_halfSpace_re_le _)
  have derivBound (w : ℂ) (hw : w ∈ S) : ‖deriv F w‖ ≤ A := by
    have bounds : -1 ≤ w.re ∧ w.re ≤ 1 := hw
    have h := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
      (f := F) (c := w) (R := 1) (C := A) (by norm_num) hd.diffContOnCl (by
        intro v hv
        apply hstrip
        have hn : ‖v-w‖ = 1 := by simpa [Metric.mem_sphere, dist_eq_norm] using hv
        have hr := Complex.abs_re_le_norm (v-w)
        rw [Complex.sub_re, hn, abs_le] at hr
        exact abs_le.mpr ⟨by linarith [bounds.1, hr.1], by linarith [bounds.2, hr.2]⟩)
    simpa only [div_one] using h
  have pair (z : ℂ) (hz : |z.re| ≤ 1) :
      -(2 * A^2 * z.re^2) ≤ (F z * star (F (-star z))).re := by
    have hzS : z ∈ S := abs_le.mp hz
    have hrS : -star z ∈ S := by
      change -1 ≤ (-star z).re ∧ (-star z).re ≤ 1
      simp only [Complex.star_def, Complex.neg_re, Complex.conj_re]
      have b := abs_le.mp hz
      constructor <;> linarith [b.1, b.2]
    have hdiff := hS.norm_image_sub_le_of_norm_deriv_le (fun w _ => hd w) derivBound hrS hzS
    have hr : z - -star z = ((2*z.re : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [Complex.star_def] <;> ring
    rw [hr, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)] at hdiff
    have hs := pow_le_pow_left₀ (norm_nonneg _) hdiff 2
    rw [mul_pow, mul_pow, sq_abs] at hs
    nlinarith [re_pair_lower (F z) (F (-star z))]
  refine ⟨2*A^2, by positivity, fun z hz => ?_⟩
  have h₁ := pair z hz
  have h₂ := pair (-z) (by simpa using hz)
  simp only [star_neg, neg_neg, Complex.neg_re, neg_sq] at h₂
  change -(2*A^2 * z.re^2) ≤ ((F z * star (F (-star z)) + F (-z) * star (F (star z)))/2).re
  rw [Complex.div_ofNat_re, Complex.add_re]
  linarith

end HilbertPolya.Weil
