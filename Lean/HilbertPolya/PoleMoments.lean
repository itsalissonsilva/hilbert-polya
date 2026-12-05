import HilbertPolya.Detection
import HilbertPolya.TestFourier
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Annihilation of the two pole moments on the full translated test space. -/
noncomputable section
open Complex MeasureTheory
open scoped ContDiff ComplexConjugate

namespace HilbertPolya.Weil

theorem laplace_translate (a : ℝ) (f : Signal) (z : ℂ) :
    laplace (translate a f) z = laplace f z * exp (-z * a) := by
  rw [laplace, laplace, ← integral_mul_const]
  let F := fun u : ℝ => f u * exp (-z * u) * exp (-z * a)
  change _ = ∫ u, F u
  rw [← integral_sub_right_eq_self F a (μ := volume)]
  apply integral_congr_ae
  filter_upwards with u
  simp only [translate, F, mul_assoc, ← Complex.exp_add, Complex.ofReal_sub]
  congr 2
  ring

private def weighted (g : Signal) (z : ℂ) (u : ℝ) : ℂ := g u * exp (-z * u)

private theorem weighted_L1 {g : Signal} (hg : Continuous g) (hc : HasCompactSupport g) (z : ℂ) :
    Integrable (weighted g z) :=
  (hg.mul (by fun_prop)).integrable_of_hasCompactSupport hc.mul_right

/-- Both roots of the deflation polynomial survive translation and arbitrary
finite complex linear combinations. -/
theorem laplace_test_zero (f : tests) (z : ℂ) (hz : z^2 = 1/4) : laplace f.val z = 0 := by
  obtain ⟨f,hf⟩ := f
  induction hf using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨a, h, hs, hc, rfl⟩ := hg
    rw [laplace_translate, laplace_deflate hs hc, hz, sub_self, zero_mul, zero_mul]
  | zero => simp [laplace]
  | add g w hg hw ihg ihw =>
    have G := test_regular ⟨g, hg⟩
    have W := test_regular ⟨w, hw⟩
    change (∫ u : ℝ, (g u + w u) * exp (-z*u)) = 0
    simp only [add_mul]
    change (∫ u : ℝ, weighted g z u + weighted w z u) = 0
    rw [integral_add (weighted_L1 G.1.continuous G.2 z) (weighted_L1 W.1.continuous W.2 z)]
    change laplace g z + laplace w z = 0
    change laplace g z = 0 at ihg
    change laplace w z = 0 at ihw
    rw [ihg, ihw, add_zero]
  | smul c g hg ih =>
    change (∫ u : ℝ, (c * g u) * exp (-z*u)) = 0
    simp_rw [mul_assoc]
    rw [integral_const_mul, show (∫ u : ℝ, g u * exp (-z*u)) = 0 from ih, mul_zero]

theorem test_pole_moments (f : tests) :
    laplace f.val (1/2) = 0 ∧ laplace f.val (-(1/2)) = 0 :=
  ⟨laplace_test_zero f _ (by norm_num), laplace_test_zero f _ (by norm_num)⟩

private def reflectedTest (g : Signal) (u : ℝ) : ℂ := star (g (-u))

private theorem weighted_corr (f g : Signal) (z : ℂ) :
    weighted (correlation f g) z = convolution (weighted f z) (weighted (reflectedTest g) z)
      (ContinuousLinearMap.mul ℂ ℂ) volume := by
  funext v
  change (∫ u : ℝ, f u * star (g (u-v))) * exp (-z*v) =
    ∫ u : ℝ, (f u * exp (-z*u)) * (star (g (-(v-u))) * exp (-z*((v-u : ℝ) : ℂ)))
  rw [← integral_mul_const]
  apply integral_congr_ae
  filter_upwards with u
  have he : exp (-z * v) = exp (-z * u) * exp (-z * ((v-u : ℝ) : ℂ)) := by
    rw [← Complex.exp_add, Complex.ofReal_sub]
    congr 1
    ring
  rw [he, neg_sub]
  ring

/-- Fubini on the compact tests, at every complex argument. -/
theorem mixed_correlation_laplace (f g : tests) (z : ℂ) :
    Integrable (fun v : ℝ => correlation f.val g.val v * exp (-z*v)) ∧
    laplace (correlation f.val g.val) z = laplace f.val z * star (laplace g.val (-star z)) := by
  have F := test_regular f
  have G := test_regular g
  have hf := weighted_L1 F.1.continuous F.2 z
  have hg : Integrable (weighted (reflectedTest g.val) z) := by
    apply weighted_L1
    · exact (G.1.continuous.comp continuous_neg).star
    · exact (G.2.comp_homeomorph (Homeomorph.neg ℝ)).comp_left (star_zero ℂ)
  change Integrable (weighted (correlation f.val g.val) z) ∧
    ∫ u, weighted (correlation f.val g.val) z u = _
  rw [weighted_corr]
  refine ⟨hf.integrable_convolution (ContinuousLinearMap.mul ℂ ℂ) hg, ?_⟩
  rw [integral_convolution (ContinuousLinearMap.mul ℂ ℂ) hf hg]
  change laplace f.val z * _ = laplace f.val z * _
  congr 1
  rw [laplace, Complex.star_def, ← integral_conj]
  let F := fun u : ℝ => conj (g.val u * exp (-(-star z) * u))
  change _ = ∫ u, F u
  rw [← integral_neg_eq_self F (μ := volume)]
  apply integral_congr_ae
  filter_upwards with u
  simp [weighted, reflectedTest, F, ← Complex.exp_conj]

/-- At either pole the first transform vanishes, for arbitrary mixed tests. -/
theorem mixed_correlation_pole (f g : tests) (z : ℂ) (hz : z^2 = 1/4) :
    Integrable (fun v : ℝ => correlation f.val g.val v * exp (-z*v)) ∧
    laplace (correlation f.val g.val) z = 0 := by
  obtain ⟨hi, he⟩ := mixed_correlation_laplace f g z
  exact ⟨hi, by rw [he, laplace_test_zero f z hz, zero_mul]⟩

/-- The real part of a complex autocorrelation is precisely its real even part. -/
theorem real_autocorrelation_even (f : tests) (v : ℝ) :
    (correlation f.val f.val (-v)).re = (correlation f.val f.val v).re := by
  have herm : star (correlation f.val f.val v) = correlation f.val f.val (-v) := by
    change conj (∫ u : ℝ, f.val u * star (f.val (u-v))) = _
    rw [← integral_conj]
    calc
      _ = ∫ u : ℝ, (fun w => f.val w * star (f.val (w - (-v)))) (u-v) := by
        apply integral_congr_ae
        filter_upwards with u
        change star (_ * star _) = f.val (u-v) * star (f.val ((u-v)-(-v)))
        rw [star_mul, star_star, sub_neg_eq_add, sub_add_cancel]
      _ = _ := integral_sub_right_eq_self (fun w : ℝ => f.val w * star (f.val (w - (-v)))) v (μ := volume)
  rw [← herm]
  rfl

/-- Both real exponential moments used by the weak prime-jump equation vanish
on the genuine evenized autocorrelation of every complex test. -/
theorem real_autocorrelation_pole (f : tests) (a : ℝ) (ha : a^2 = 1/4) :
    (∫ v : ℝ, (correlation f.val f.val v).re * Real.exp (-a*v)) = 0 := by
  have hcast : (a : ℂ)^2 = 1/4 := by
    rw [← Complex.ofReal_pow, ha, Complex.ofReal_div] <;> norm_num
  obtain ⟨hi, hz⟩ := mixed_correlation_pole f f (a : ℂ) hcast
  have he (u : ℝ) : exp (-(a : ℂ)*u) = (Real.exp (-a*u) : ℂ) := by
    rw [Complex.ofReal_exp, Complex.ofReal_mul, Complex.ofReal_neg]
  calc
    _ = ∫ v : ℝ, (correlation f.val f.val v * exp (-(a : ℂ)*v)).re := by
      apply integral_congr_ae
      filter_upwards with v
      change (correlation f.val f.val v).re * Real.exp (-a*v) =
        (correlation f.val f.val v * exp (-(a : ℂ)*v)).re
      rw [he v]
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    _ = (laplace (correlation f.val f.val) (a : ℂ)).re := integral_re hi
    _ = 0 := by rw [hz]; rfl

end HilbertPolya.Weil
