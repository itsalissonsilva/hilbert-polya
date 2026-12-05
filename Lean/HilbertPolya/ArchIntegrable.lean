import HilbertPolya.FormLaws
import HilbertPolya.Samples
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Recovering absolute integrability of the archimedean integrands from
Parseval and a nonzero diagonal archimedean integral. -/

noncomputable section
open Filter MeasureTheory Complex
open scoped ComplexConjugate

namespace HilbertPolya.Weil

private theorem continuous_fourier_test (f : tests) : Continuous (fourier f.val) := by
  obtain ⟨hs, hc⟩ := test_regular f
  unfold fourier
  apply continuous_of_dominated (bound := fun u => ‖f.val u‖)
  · intro t
    exact (hs.continuous.mul (by fun_prop)).aestronglyMeasurable
  · intro t
    filter_upwards with u
    simp [Complex.norm_exp, Complex.mul_re, Complex.mul_im]
  · exact (hs.continuous.integrable_of_hasCompactSupport hc).norm
  · filter_upwards with u
    fun_prop

private theorem measurable_archTerm (f g : tests) : Measurable (archTerm f g) := by
  have hm : Measurable (fun t : ℝ => digamma (1 / 4 + I * (t : ℂ) / 2)) :=
    meromorphic_digamma.measurable.comp (Continuous.measurable (by fun_prop))
  have hw : Measurable archWeight := (Complex.continuous_re.measurable.comp hm).sub measurable_const
  unfold archTerm
  exact (((Complex.continuous_ofReal.measurable.comp hw).mul
    (continuous_fourier_test g).measurable).mul (continuous_fourier_test f).star.measurable).div_const _

private def factorNorm (t : ℝ) := ‖((archWeight t : ℂ) / (2 * (Real.pi : ℂ)))‖

private theorem arch_norm (f g : tests) (t : ℝ) :
    ‖archTerm f g t‖ = factorNorm t * (‖fourierAt t g‖ * ‖fourierAt t f‖) := by
  change ‖(archWeight t : ℂ) * fourier g.val t * star (fourier f.val t) / (2 * (Real.pi : ℂ))‖ =
    ‖(archWeight t : ℂ) / (2 * (Real.pi : ℂ))‖ * (‖fourier g.val t‖ * ‖fourier f.val t‖)
  simp only [norm_mul, norm_div, norm_star]
  ring

theorem integrable_diag_sub {f g : tests} (hf : Integrable (archTerm f f))
    (hg : Integrable (archTerm g g)) : Integrable (archTerm (f - g) (f - g)) := by
  apply ((hf.norm.add hg.norm).const_mul (2 : ℝ)).mono' (measurable_archTerm _ _).aestronglyMeasurable
  filter_upwards with t
  change ‖archTerm (f - g) (f - g) t‖ ≤ 2 * (‖archTerm f f t‖ + ‖archTerm g g t‖)
  simp only [arch_norm, map_sub, ← sq]
  have h : ‖fourierAt t f - fourierAt t g‖^2 ≤
      2 * (‖fourierAt t f‖^2 + ‖fourierAt t g‖^2) := by
    calc
      _ ≤ (‖fourierAt t f‖ + ‖fourierAt t g‖)^2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2
      _ ≤ _ := by nlinarith [sq_nonneg (‖fourierAt t f‖ - ‖fourierAt t g‖)]
  calc
    _ ≤ factorNorm t * (2 * (‖fourierAt t f‖^2 + ‖fourierAt t g‖^2)) :=
      mul_le_mul_of_nonneg_left h (norm_nonneg _)
    _ = _ := by ring

theorem integrable_mixed {f g : tests} (hf : Integrable (archTerm f f))
    (hg : Integrable (archTerm g g)) : Integrable (archTerm f g) := by
  apply (hf.norm.add hg.norm).mono' (measurable_archTerm _ _).aestronglyMeasurable
  filter_upwards with t
  change ‖archTerm f g t‖ ≤ ‖archTerm f f t‖ + ‖archTerm g g t‖
  simp only [arch_norm, ← mul_add]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  nlinarith [sq_nonneg (‖fourierAt t f‖ - ‖fourierAt t g‖),
    mul_nonneg (norm_nonneg (fourierAt t f)) (norm_nonneg (fourierAt t g))]

def primeSum (f g : tests) := ∑' n, primeTerm f g n

theorem prime_parallelogram (f g : tests) :
    primeSum (f+g) (f+g) + primeSum (f-g) (f-g) =
      2 * (primeSum f f + primeSum g g) := by
  have addL (u v w : tests) : primeSum (u+v) w = primeSum u w + primeSum v w := by
    unfold primeSum
    simp_rw [primeAdd]
    exact (summable_of_hasFiniteSupport (primeTerm_finiteSupport u w)).tsum_add
      (summable_of_hasFiniteSupport (primeTerm_finiteSupport v w))
  have swap (u v : tests) : star (primeSum v u) = primeSum u v := by
    unfold primeSum
    rw [tsum_star]
    exact tsum_congr (primeSwap u v)
  have addR (u v w : tests) : primeSum u (v+w) = primeSum u v + primeSum u w := by
    rw [← swap u (v+w), addL, star_add, swap, swap]
  have subL (u v w : tests) : primeSum (u-v) w = primeSum u w - primeSum v w := by
    apply eq_sub_of_add_eq
    rw [← addL, sub_add_cancel]
  have subR (u v w : tests) : primeSum u (v-w) = primeSum u v - primeSum u w := by
    apply eq_sub_of_add_eq
    rw [← addR, sub_add_cancel]
  rw [addL, addR, addR, subL, subR, subR]
  ring

private def archReal (f : tests) := (∫ ξ, archTerm f f ξ).re

private theorem arch_parallelogram (hp : FourierParseval) (f g : tests) :
    archReal (f+g) + archReal (f-g) = 2 * (archReal f + archReal g) := by
  have hs (u : tests) : archReal u = ‖samplesLinear hp u‖ ^ 2 + (primeSum u u).re := by
    have hv := samplesLinear_norm_sq hp u
    rw [form_terms, Complex.sub_re] at hv
    unfold archReal primeSum
    linarith
  have hP := congrArg Complex.re (prime_parallelogram f g)
  simp only [two_mul, Complex.add_re] at hP
  simp only [hs, map_add, map_sub]
  linarith [parallelogram_law_with_norm ℂ (samplesLinear hp f) (samplesLinear hp g)]

/-- Absolute integrability of every mixed prime-form archimedean term follows
from one nonzero diagonal integral. Parseval is used only in the parallelogram law. -/
theorem archIntegrable_of_parseval_of_witness (hp : FourierParseval)
    (hw : ∃ f : tests, (∫ ξ, archTerm f f ξ) ≠ 0) : ∀ f g : tests, Integrable (archTerm f g) := by
  obtain ⟨u, hu⟩ := hw
  have huI : Integrable (archTerm u u) := Integrable.of_integral_ne_zero hu
  have hdiag (v : tests) : Integrable (archTerm v v) := by
    by_contra hv
    have hplus : ¬ Integrable (archTerm (u+v) (u+v)) := fun h =>
      hv (by simpa using integrable_diag_sub h huI)
    have hminus : ¬ Integrable (archTerm (u-v) (u-v)) := fun h =>
      hv (by simpa using integrable_diag_sub huI h)
    have hpar := arch_parallelogram hp u v
    simp only [archReal, integral_undef hplus, integral_undef hminus, integral_undef hv,
      Complex.zero_re, add_zero] at hpar
    have hconj : conj (∫ ξ, archTerm u u ξ) = ∫ ξ, archTerm u u ξ := by
      rw [← integral_conj]
      exact integral_congr_ae (ae_of_all _ fun ξ => archSwap u u ξ)
    have him := congrArg Complex.im hconj
    simp only [Complex.conj_im] at him
    apply hu
    apply Complex.ext <;> simp only [Complex.zero_re, Complex.zero_im] <;> linarith
  exact fun f g => integrable_mixed (hdiag f) (hdiag g)

end HilbertPolya.Weil
