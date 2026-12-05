import HilbertPolya.Weil
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Support

noncomputable section
open MeasureTheory
open scoped ContDiff
namespace HilbertPolya.Weil

private def regular : Submodule ℂ Signal where
  carrier := {f | ContDiff ℝ ∞ f ∧ HasCompactSupport f}
  zero_mem' := ⟨contDiff_const, HasCompactSupport.zero⟩
  add_mem' := fun hf hg => ⟨hf.1.add hg.1, hf.2.add hg.2⟩
  smul_mem' := fun c f hf => ⟨contDiff_const.smul hf.1, hf.2.smul_left⟩

theorem test_regular (f : tests) : ContDiff ℝ ∞ f.val ∧ HasCompactSupport f.val := by
  have hsub : tests ≤ regular := by
    apply Submodule.span_le.mpr
    rintro _ ⟨a, h, hs, hc, rfl⟩
    have hd := (contDiff_infty_iff_deriv.mp hs).2
    have hdd := (contDiff_infty_iff_deriv.mp hd).2
    have hdef : deflate h = -(deriv (deriv h)) + (4 : ℂ)⁻¹ • h := by
      funext t
      simp [deflate, div_eq_mul_inv, mul_comm]
    have hregular : deflate h ∈ regular := by
      rw [hdef]
      exact regular.add_mem (regular.neg_mem ⟨hdd, hc.deriv.deriv⟩)
        (regular.smul_mem _ ⟨hs, hc⟩)
    obtain ⟨hs', hc'⟩ := hregular
    refine ⟨hs'.comp (contDiff_id.sub contDiff_const), ?_⟩
    change HasCompactSupport (fun t => deflate h (t - a))
    simpa [sub_eq_add_neg, Function.comp_def] using
      hc'.comp_homeomorph (Homeomorph.addRight (-a))
  exact hsub f.property

private theorem fourier_integrable (f : tests) (ξ : ℝ) :
    Integrable (fun t : ℝ => f.val t * Complex.exp (-Complex.I * (ξ : ℂ) * t)) := by
  obtain ⟨hs, hc⟩ := test_regular f
  apply Continuous.integrable_of_hasCompactSupport (hs.continuous.mul (by fun_prop))
  exact hc.mul_right

/-- Fourier evaluation on the actual compact test space is complex-linear. -/
def fourierAt (ξ : ℝ) : tests →ₗ[ℂ] ℂ where
  toFun f := fourier f.val ξ
  map_add' f g := by
    change (∫ u : ℝ, (f.val u + g.val u) * _) = _
    simp only [add_mul]
    exact integral_add (fourier_integrable f ξ) (fourier_integrable g ξ)
  map_smul' c f := by
    change (∫ u : ℝ, (c * f.val u) * _) = c * _
    simpa only [fourier, mul_assoc] using integral_const_mul c
      (fun u : ℝ => f.val u * Complex.exp (-Complex.I * (ξ : ℂ) * u))

end HilbertPolya.Weil
