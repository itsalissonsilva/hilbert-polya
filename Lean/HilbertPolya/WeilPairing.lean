import HilbertPolya.PoleMoments

noncomputable section
open Complex MeasureTheory
open scoped ComplexConjugate
namespace HilbertPolya.Weil

theorem integrable_real_autocorrelation_laplace (f : tests) (z : ℂ) :
    Integrable (fun u : ℝ => ((correlation f.val f.val u).re : ℂ) * exp (-z*u)) := by
  let C := correlation f.val f.val
  let A (w : ℂ) (u : ℝ) := C u * exp (-w*u)
  have hA (w : ℂ) : Integrable (A w) := (mixed_correlation_laplace f f w).1
  have hbar : Integrable (fun u => conj (A (star z) u)) :=
    (@RCLike.conjLIE ℂ _).toLinearIsometry.toContinuousLinearMap.integrable_comp (hA _)
  apply ((hA z).add hbar).div_const (2 : ℂ) |>.congr
  filter_upwards with u
  change (A z u + conj (A (star z) u)) / 2 = ((C u).re : ℂ) * exp (-z*u)
  simp only [A, map_mul, ← Complex.exp_conj, map_neg, Complex.conj_ofReal, Complex.star_def,
    Complex.conj_conj]
  rw [← add_mul, Complex.add_conj]
  push_cast
  ring

/-- Transforming the real part after the full mixed test is assembled gives
the entire evenized multiplier used by the prime-side contour formula. -/
theorem laplace_real_autocorrelation (f : tests) (z : ℂ) :
    laplace (fun u => ((correlation f.val f.val u).re : ℂ)) z = multiplier f.val z := by
  let C := correlation f.val f.val
  let A (w : ℂ) (u : ℝ) := C u * exp (-w*u)
  have hA (w : ℂ) : Integrable (A w) := (mixed_correlation_laplace f f w).1
  have hbar : Integrable (fun u => conj (A (star z) u)) :=
    (@RCLike.conjLIE ℂ _).toLinearIsometry.toContinuousLinearMap.integrable_comp (hA _)
  have hid (u : ℝ) : ((C u).re : ℂ) * exp (-z*u) =
      (A z u + conj (A (star z) u)) / 2 := by
    simp only [A, map_mul, ← Complex.exp_conj, map_neg, Complex.conj_ofReal, Complex.star_def,
      Complex.conj_conj]
    rw [← add_mul]
    rw [Complex.add_conj]
    push_cast
    ring
  change (∫ u : ℝ, ((C u).re : ℂ) * exp (-z*u)) = _
  simp_rw [hid, div_eq_mul_inv]
  rw [integral_mul_const, integral_add (hA _) hbar, integral_conj]
  change (laplace C z + conj (laplace C (star z))) * _ = _
  rw [(mixed_correlation_laplace f f z).2, (mixed_correlation_laplace f f (star z)).2]
  simp [multiplier, Complex.star_def, div_eq_mul_inv, mul_comm]

end HilbertPolya.Weil
