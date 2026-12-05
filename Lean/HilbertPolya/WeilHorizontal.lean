import HilbertPolya.WeilStripDecay
import Mathlib.Analysis.Calculus.LogDeriv

noncomputable section
open Complex Set
namespace HilbertPolya.Weil

/-- A polynomial good-height bound on the log derivative controls the
actual horizontal contour error, uniformly for the upper and lower edges.
The test-dependent constant is chosen before the height or its bound. -/
theorem weil_horizontal_error (f : tests) (k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (H : ℂ → ℂ) (T M : ℝ), 0 < |T| → 0 ≤ M →
    (∀ x ∈ Icc (-1:ℝ) 1,
      ‖H ((x:ℂ)+T*I)‖ ≤ M * |T|^k) →
    ‖∫ x : ℝ in (-1:ℝ)..1, multiplier f.val ((x:ℂ)+T*I) *
      H ((x:ℂ)+T*I)‖ ≤ 2*C*M/|T| := by
  obtain ⟨C,hC,h⟩ := multiplier_strip_rapid 1 (k+1) f
  refine ⟨C,hC,fun H T M hT hM hL => ?_⟩
  have est : ∀ x ∈ uIoc (-1:ℝ) 1,
      ‖multiplier f.val ((x:ℂ)+T*I) * H ((x:ℂ)+T*I)‖ ≤ C*M/|T| := by
    intro x hx
    rw [uIoc_of_le (by norm_num : (-1:ℝ)≤1)] at hx
    let z := (x:ℂ)+T*I
    have hz : |z.re| ≤ 1 := by simpa [z,Complex.add_re] using abs_le.mpr ⟨hx.1.le,hx.2⟩
    have him : |T| ≤ ‖z‖ := by simpa [z,Complex.add_im] using Complex.abs_im_le_norm z
    have Htest : |T|^(k+1) * ‖multiplier f.val z‖ ≤ C :=
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hT.le him _) (norm_nonneg _)).trans (h z hz)
    have HL : ‖H z‖ ≤ M*|T|^k := hL x ⟨hx.1.le,hx.2⟩
    change ‖multiplier f.val z * H z‖ ≤ _
    rw [norm_mul]
    apply (mul_le_mul_of_nonneg_left HL (norm_nonneg _)).trans
    apply (le_div_iff₀ hT).mpr
    rw [pow_succ] at Htest
    nlinarith only [mul_le_mul_of_nonneg_right Htest hM]
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const est
  norm_num at hint
  convert hint using 1 <;> ring

end HilbertPolya.Weil
