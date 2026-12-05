import HilbertPolya.TestFourier
import HilbertPolya.Detection
import Mathlib.Analysis.Calculus.Deriv.Shift

noncomputable section
open scoped ContDiff
namespace HilbertPolya.Weil

private theorem deriv_deflate {h : Signal} (hs : ContDiff ℝ ∞ h) :
    deriv (deflate h) = deflate (deriv h) := by
  have hd := (contDiff_infty_iff_deriv.mp hs).2
  have hdd := (contDiff_infty_iff_deriv.mp hd).2
  funext u
  have h1 := (hdd.differentiable (by simp) u).hasDerivAt.neg
  have h2 := (hs.differentiable (by simp) u).hasDerivAt.mul_const ((4 : ℂ)⁻¹)
  change deriv (fun t => -deriv (deriv h) t + h t / 4) u =
    -deriv (deriv (deriv h)) u + deriv h u / 4
  simpa only [div_eq_mul_inv, Pi.add_def, Pi.neg_def] using (h1.add h2).deriv

theorem deriv_mem_tests (f : tests) : deriv f.val ∈ tests := by
  apply Submodule.span_induction (p := fun g _ => deriv g ∈ tests) _ _ _ _ f.property
  · rintro _ ⟨a, h, hs, hc, rfl⟩
    apply Submodule.subset_span
    refine ⟨a, deriv h, (contDiff_infty_iff_deriv.mp hs).2, hc.deriv, ?_⟩
    funext u
    change deriv (fun t => deflate h (t - a)) u = deflate (deriv h) (u - a)
    rw [deriv_comp_sub_const, deriv_deflate hs]
  · simp
  · intro f g hf hg df dg
    have hdiff (k : tests) : Differentiable ℝ k.val :=
      (test_regular k).1.differentiable (by simp)
    have he : deriv (f + g) = deriv f + deriv g := by
      funext t
      exact deriv_add (hdiff ⟨f, hf⟩ t) (hdiff ⟨g, hg⟩ t)
    rw [he]
    exact tests.add_mem df dg
  · intro c f hf df
    have he : deriv (c • f) = c • deriv f := by
      funext t
      exact (HasDerivAt.const_smul c
        ((test_regular ⟨f, hf⟩).1.differentiable (by simp) t).hasDerivAt).deriv
    rw [he]
    exact tests.smul_mem _ df

def differential (f : tests) : tests :=
  (-Complex.I) • (⟨deriv f.val, deriv_mem_tests f⟩ : tests)

theorem fourier_differential (f : tests) (ξ : ℝ) :
    fourier (differential f).val ξ = (ξ : ℂ) * fourier f.val ξ := by
  let g : tests := ⟨deriv f.val, deriv_mem_tests f⟩
  change fourierAt ξ ((-Complex.I) • g) = _
  rw [map_smul]
  have h := laplace_deriv (test_regular f).1 (test_regular f).2 (Complex.I * (ξ : ℂ))
  change -Complex.I * fourier (deriv f.val) ξ = _
  have hF : fourier (deriv f.val) ξ = (Complex.I * (ξ : ℂ)) * fourier f.val ξ := by
    simpa [laplace, fourier, neg_mul] using h
  rw [hF, ← mul_assoc, ← mul_assoc]
  simp

end HilbertPolya.Weil
