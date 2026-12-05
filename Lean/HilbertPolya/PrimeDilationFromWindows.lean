import HilbertPolya.WindowCutoff
import HilbertPolya.WeilContour
import HilbertPolya.XiHorizontalBounds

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

/-- The generator and its maximal graph are constructed from the completed
prime form. Each Fourier coordinate is indexed by one distinct ordinate. -/
theorem prime_dilation_of_sparsePrimeWindows (hw : SparsePrimeWindows) :
    let transfer := windowTransfer_of_primeCutoff (primeCutoffTransfer_of_sparsePrimeWindows hw)
    letI : FormLaws := formLaws_of_archIntegrable (archIntegrable_of_windowTransfer transfer mixedWeil_explicitFormula)
    letI : Fact Positive := ⟨positive_of_windowTransfer transfer mixedWeil_explicitFormula⟩
    IsSelfAdjoint generator ∧
      {s : ℂ | IsNontrivialZetaZero s} = (fun z : ℂ => 1/2+I*z) '' partialSpectrum generator ∧
      ∃ e : Space ≃ₗᵢ[ℂ] HilbertSeq lineOrdinates,
        (∀ (f : TestVector) (γ : lineOrdinates), e (FormCompletion.embed f) γ = sample (asTest f) γ) ∧
        (∀ x y : Space, (x,y) ∈ generator.graph ↔
          ∀ γ : lineOrdinates, e y γ = (γ.val : ℂ) * e x γ) := by
  have hs := prime_dilation_spectral_theorem (primeCutoffTransfer_of_sparsePrimeWindows hw) mixedWeil_explicitFormula
  exact ⟨hs.1, hs.2, prime_dilation_fourier_model (primeCutoffTransfer_of_sparsePrimeWindows hw) mixedWeil_explicitFormula⟩

end HilbertPolya.Weil
