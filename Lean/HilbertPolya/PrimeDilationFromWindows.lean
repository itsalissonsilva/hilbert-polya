import HilbertPolya.WindowCutoff
import HilbertPolya.WeilContour
import HilbertPolya.XiHorizontalBounds
import HilbertPolya.AggregateCutoff
import HilbertPolya.AggregatePartition
import HilbertPolya.AggregateStrip

noncomputable section
open Complex Set
namespace HilbertPolya.Weil

/-- The prime-side explicit formula for every complex test, proved by
exhausting rectangles before any application of the prime-window criterion. -/
theorem mixedWeil_explicitFormula : MixedExplicitFormula := by
  obtain ⟨M, hM, T, ht, hp, hb, hL⟩ := xi_good_horizontal_sequence
  apply mixedExplicitFormula_of_heights T ht hp hb 4 M hM
  intro n x hx
  apply hL
  · simpa using (abs_le.mpr hx : |x| ≤ 1)
  · simp [abs_of_pos (hp n)]

/-- The shrinking-strip inequality gives the sign at each fixed height.
The good-height limit then recovers the diagonal of the prime form. -/
theorem positive_of_sparsePrimeWindows (hw : SparsePrimeWindows) : Positive := by
  intro f
  obtain ⟨M, hM, T, ht, hp, hb, hL⟩ := xi_good_horizontal_sequence
  have hlim := rectTotal_tendsto_form_of_heights T ht hp hb 4 M hM (by
    intro n x hx
    apply hL
    · simpa using (abs_le.mpr hx : |x| ≤ 1)
    · simp [abs_of_pos (hp n)]) f
  have hreal := Complex.continuous_re.continuousAt.tendsto.comp hlim
  apply ge_of_tendsto (by simpa only [Complex.ofReal_re] using hreal)
  apply Filter.Eventually.of_forall
  intro n
  apply aggregate_strip_nonneg f (T n)
  intro ε hε
  apply exists_small_central_total f (hp n) (hb n) _ hε
  intro a b hab hside hframe
  exact outer_rect_residueTotal_zero hw f hab (hp n).le hside hframe

/-- Once the prime form is positive, its unitary dilation orbits supply the
correlation bound used to identify the spectrum of its Stone generator. -/
theorem prime_dilation_of_positive (hp : Positive) :
    letI : FormLaws := formLaws_of_archIntegrable (archIntegrable_of_positive hp)
    letI : Fact Positive := ⟨hp⟩
    IsSelfAdjoint generator ∧
      {s : ℂ | IsNontrivialZetaZero s} = (fun z : ℂ => 1/2+I*z) '' partialSpectrum generator ∧
      ∃ e : Space ≃ₗᵢ[ℂ] HilbertSeq lineOrdinates,
        (∀ (f : TestVector) (γ : lineOrdinates), e (FormCompletion.embed f) γ = sample (asTest f) γ) ∧
        (∀ x y : Space, (x,y) ∈ generator.graph ↔
          ∀ γ : lineOrdinates, e y γ = (γ.val : ℂ) * e x γ) := by
  letI : FormLaws := formLaws_of_archIntegrable (archIntegrable_of_positive hp)
  letI : Fact Positive := ⟨hp⟩
  have hself : IsSelfAdjoint generator := prime_generator_of_positive hp
  have hc : PrimeCutoffTransfer := by
    apply primeCutoffTransfer_of_bounded_primeCorrelation
    intro f
    refine ⟨(form f.val f.val).re, ?_⟩
    intro u _
    exact abs_re_form_translate_le_self f u
  have horbit := windowTransfer_of_primeCutoff hc
  let s := sampling_of_parseval (fourierParseval_of_windowTransfer horbit mixedWeil_explicitFormula)
  exact ⟨hself, generator_zero_locations s horbit, s.fourier_model⟩

/-- The generator and its maximal graph are constructed from the completed
prime form. Each Fourier coordinate is indexed by one distinct ordinate. -/
theorem prime_dilation_of_sparsePrimeWindows (hw : SparsePrimeWindows) :
    let hp := positive_of_sparsePrimeWindows hw
    letI : FormLaws := formLaws_of_archIntegrable (archIntegrable_of_positive hp)
    letI : Fact Positive := ⟨hp⟩
    IsSelfAdjoint generator ∧
      {s : ℂ | IsNontrivialZetaZero s} = (fun z : ℂ => 1/2+I*z) '' partialSpectrum generator ∧
      ∃ e : Space ≃ₗᵢ[ℂ] HilbertSeq lineOrdinates,
        (∀ (f : TestVector) (γ : lineOrdinates), e (FormCompletion.embed f) γ = sample (asTest f) γ) ∧
        (∀ x y : Space, (x,y) ∈ generator.graph ↔
          ∀ γ : lineOrdinates, e y γ = (γ.val : ℂ) * e x γ) := by
  exact prime_dilation_of_positive (positive_of_sparsePrimeWindows hw)

end HilbertPolya.Weil
