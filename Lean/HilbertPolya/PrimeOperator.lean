import HilbertPolya.Identification
import HilbertPolya.PositivityIntegrable

/-! The prime-side operator under the two analytic statements of Log 55. -/
noncomputable section
open MeasureTheory

namespace HilbertPolya.Weil

/-- Once the sign of the prime form is available, its own correlation
identities suffice to construct the self-adjoint generator. -/
theorem prime_generator_of_positive (hp : Positive) :
    letI : FormLaws := formLaws_of_archIntegrable (archIntegrable_of_positive hp)
    letI : Fact Positive := ⟨hp⟩
    IsSelfAdjoint generator := by
  letI : FormLaws := formLaws_of_archIntegrable (archIntegrable_of_positive hp)
  letI : Fact Positive := ⟨hp⟩
  exact generator_isSelfAdjoint (continuous_test_orbit (archIntegrable_of_positive hp))

theorem archIntegrable_of_windowTransfer (hw : WindowTransfer) (hef : MixedExplicitFormula) :
    ∀ f g : tests, Integrable (archTerm f g) :=
  archIntegrable_of_positive (positive_of_windowTransfer hw hef)

/-- Conditional Hilbert–Pólya theorem for the operator constructed from
the prime form. Both analytic inputs have explicit definitions. -/
theorem prime_dilation_spectral_theorem (hc : PrimeCutoffTransfer) (hef : MixedExplicitFormula) :
    let hw := windowTransfer_of_primeCutoff hc
    letI : FormLaws := formLaws_of_archIntegrable (archIntegrable_of_windowTransfer hw hef)
    letI : Fact Positive := ⟨positive_of_windowTransfer hw hef⟩
    IsSelfAdjoint generator ∧ {z : ℂ | IsNontrivialZetaZero z} =
      (fun z : ℂ => 1 / 2 + Complex.I * z) '' partialSpectrum generator :=
  hilbertPolya_of_primeCutoff (archIntegrable_of_windowTransfer
    (windowTransfer_of_primeCutoff hc) hef) hc hef

/-- The same hypotheses identify the maximal domain, the action and the
multiplicity-weighted coordinates on the dense prime-side tests. -/
theorem prime_dilation_fourier_model (hc : PrimeCutoffTransfer) (hef : MixedExplicitFormula) :
    let hw := windowTransfer_of_primeCutoff hc
    letI : FormLaws := formLaws_of_archIntegrable (archIntegrable_of_windowTransfer hw hef)
    letI : Fact Positive := ⟨positive_of_windowTransfer hw hef⟩
    ∃ e : Space ≃ₗᵢ[ℂ] HilbertSeq lineOrdinates,
      (∀ (f : TestVector) (γ : lineOrdinates), e (FormCompletion.embed f) γ = sample (asTest f) γ) ∧
      (∀ x y : Space, (x, y) ∈ generator.graph ↔
        ∀ γ : lineOrdinates, e y γ = (γ.val : ℂ) * e x γ) := by
  let hw := windowTransfer_of_primeCutoff hc
  letI : FormLaws := formLaws_of_archIntegrable (archIntegrable_of_windowTransfer hw hef)
  letI : Fact Positive := ⟨positive_of_windowTransfer hw hef⟩
  let s := sampling_of_parseval (fourierParseval_of_windowTransfer hw hef)
  refine ⟨s.unitary, ?_, ?_⟩
  · intro f γ
    rw [s.unitary_embed, s.coordinate]
  · intro x y
    exact (generator_graph_in_coordinates _ _ _ s.intertwines x y).trans
      mem_diagonalOperator_graph

end HilbertPolya.Weil
