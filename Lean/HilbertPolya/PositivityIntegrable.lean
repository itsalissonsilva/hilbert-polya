import HilbertPolya.ArchIntegrable
import HilbertPolya.PrimeWitness

noncomputable section
open MeasureTheory Complex

namespace HilbertPolya.Weil

private theorem primeSum_scaled (c : ℂ) (u : tests) :
    primeSum (c • u) (c • u) = (star c * c) * primeSum u u := by
  unfold primeSum
  rw [← tsum_mul_left]
  apply tsum_congr
  intro n
  have h := primeSwap u (c • u) n
  rw [primeSmul, star_mul, star_star, primeSwap] at h
  rw [primeSmul, ← h]
  ring

private theorem integrable_diag_scaled (c : ℂ) (u : tests) (hu : Integrable (archTerm u u)) :
    Integrable (archTerm (c • u) (c • u)) := by
  apply (hu.const_mul (star c * c)).congr
  filter_upwards with t
  have h := (fourierAt t).map_smul c u
  change fourier (c • u).val t = c * fourier u.val t at h
  simp only [archTerm, h, star_mul]
  ring

/-- Positivity of the prime-side form forces integrability of all its mixed
archimedean terms. A positive first-prime jump prevents a nonintegrable
diagonal from persisting after translation within the vector space of tests. -/
theorem archIntegrable_of_positive (hp : Positive) :
    ∀ f g : tests, Integrable (archTerm f g) := by
  have nonpos (f : tests) (hf : ¬ Integrable (archTerm f f)) : (primeSum f f).re ≤ 0 := by
    have h := hp f
    rw [form_terms, integral_undef hf, zero_sub, Complex.neg_re] at h
    exact nonpos_of_neg_nonneg h
  obtain ⟨u, hu⟩ := exists_positive_prime_sum
  change 0 < (primeSum u u).re at hu
  have hI : Integrable (archTerm u u) := by
    by_contra h
    exact (not_lt_of_ge (nonpos u h)) hu
  have hdiag (v : tests) : Integrable (archTerm v v) := by
    by_contra hv
    let p := (primeSum u u).re
    let q := (primeSum v v).re
    let c := Real.sqrt ((|q| + 1) / p)
    let w := (c : ℂ) • u
    have hp₀ : 0 < p := hu
    have hc : c^2 * p = |q| + 1 := by
      rw [show c^2 = (|q| + 1) / p from Real.sq_sqrt (div_nonneg (by positivity) hp₀.le)]
      exact div_mul_cancel₀ _ hp₀.ne'
    have hw : Integrable (archTerm w w) := integrable_diag_scaled _ _ hI
    have hplus : ¬ Integrable (archTerm (w+v) (w+v)) := fun h =>
      hv (by simpa using integrable_diag_sub h hw)
    have hminus : ¬ Integrable (archTerm (w-v) (w-v)) := fun h =>
      hv (by simpa using integrable_diag_sub hw h)
    have hscaled : (primeSum w w).re = c^2 * p := by
      rw [show w = (c : ℂ) • u from rfl, primeSum_scaled]
      simp [p, Complex.mul_re, Complex.mul_im, sq]
    have hpar := congrArg Complex.re (prime_parallelogram w v)
    simp only [two_mul, Complex.add_re] at hpar
    have hplus' := nonpos _ hplus
    have hminus' := nonpos _ hminus
    change _ = (primeSum w w).re + q + ((primeSum w w).re + q) at hpar
    rw [hscaled, hc] at hpar
    linarith [neg_abs_le q]
  exact fun f g => integrable_mixed (hdiag f) (hdiag g)

end HilbertPolya.Weil
