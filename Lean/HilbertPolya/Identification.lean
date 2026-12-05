import HilbertPolya.SpectralTransport
import HilbertPolya.WeilDilation
import HilbertPolya.WeilTransfer
import HilbertPolya.ZeroDetection
import HilbertPolya.Samples
import HilbertPolya.Synthesis
import HilbertPolya.TestDerivative
import HilbertPolya.Parseval
import HilbertPolya.FormLaws
import HilbertPolya.PrimeCutoff
import HilbertPolya.PrimeContinuity

/-! Fourier identification of the prime-side generator. Parseval supplies
the isometry and translation invariance proves its dense range. -/
noncomputable section
open UniformSpace
namespace HilbertPolya.Weil

section Model
variable [FormLaws] [Fact Positive]

structure Sampling where
  map : TestVector →ₗ[ℂ] HilbertSeq lineOrdinates
  coordinate (f : TestVector) (γ : lineOrdinates) : map f γ = sample (asTest f) γ
  norm_eq (f : TestVector) : ‖map f‖ = ‖f‖

def sampling_of_parseval (hp : FourierParseval) : Sampling where
  map := samplesLinear hp
  coordinate _ _ := rfl
  norm_eq f := by
    have h := samplesLinear_norm_sq hp (asTest f)
    have h' : ‖f‖ ^ 2 = (form (asTest f).val (asTest f).val).re :=
      norm_sq_eq_re_inner (𝕜 := ℂ) f
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (h.trans h'.symm)

theorem Sampling.shift_map (s : Sampling) (t : ℝ) (f : TestVector) :
    s.map (shift t f) = HilbertPolya.dilation (fun γ : lineOrdinates => γ.val) t (s.map f) := by
  apply lp.ext
  funext γ
  rw [HilbertPolya.dilation_apply, s.coordinate, s.coordinate]
  change (Real.sqrt (zeroMultiplicity γ) : ℂ) * fourier (translate t (asTest f).val) γ.val = _
  rw [fourier_translate]
  simp only [sample, Complex.ofReal_neg, Complex.ofReal_mul]
  rw [show -Complex.I * (γ.val : ℂ) * (t : ℂ) = Complex.I * -((t : ℂ) * (γ.val : ℂ)) by ring]
  ring

theorem Sampling.dense (s : Sampling) : DenseRange s.map := by
  apply dense_of_dilation_invariant (a := fun γ : lineOrdinates => γ.val)
    Subtype.val_injective (LinearMap.range s.map)
  · rintro t x ⟨f, rfl⟩
    exact ⟨shift t f, s.shift_map t f⟩
  · intro γ
    obtain ⟨f, hf⟩ := exists_nonzero_fourier γ.val
    let v : TestVector := f
    refine ⟨s.map v, ⟨v, rfl⟩, ?_⟩
    rw [s.coordinate]
    refine mul_ne_zero ?_ hf
    exact Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr (by exact_mod_cast zeroMultiplicity_pos γ)))

def Sampling.unitary (s : Sampling) : Space ≃ₗᵢ[ℂ] HilbertSeq lineOrdinates :=
  (LinearEquiv.refl ℂ TestVector).extendOfIsometry FormCompletion.embed s.map
    FormCompletion.embed_dense s.dense (fun f => by
      simpa only [LinearEquiv.refl_apply, FormCompletion.embed,
        LinearIsometry.coe_toLinearMap, LinearIsometry.norm_map] using s.norm_eq f)

theorem Sampling.unitary_embed (s : Sampling) (f : TestVector) :
    s.unitary (FormCompletion.embed f) = s.map f := by
  apply LinearEquiv.extendOfIsometry_eq

theorem Sampling.intertwines (s : Sampling) (t : ℝ) (x : Space) :
    s.unitary (dilation t x) = HilbertPolya.dilation (fun γ : lineOrdinates => γ.val) t (s.unitary x) := by
  refine Completion.induction_on x (isClosed_eq
    (s.unitary.continuous.comp (dilation t).continuous)
    ((HilbertPolya.dilation _ t).continuous.comp s.unitary.continuous)) ?_
  intro f
  change s.unitary (dilation t (FormCompletion.embed f)) =
    HilbertPolya.dilation (fun γ : lineOrdinates => γ.val) t (s.unitary (FormCompletion.embed f))
  rw [dilation_embed, s.unitary_embed, s.unitary_embed]
  exact s.shift_map t f

/-- The Fourier sampling isometry carries the whole generator graph
to the maximal multiplication graph, including its domain. -/
theorem Sampling.fourier_model (s : Sampling) :
    ∃ e : Space ≃ₗᵢ[ℂ] HilbertSeq lineOrdinates,
      (∀ (f : TestVector) (γ : lineOrdinates), e (FormCompletion.embed f) γ = sample (asTest f) γ) ∧
      (∀ x y : Space, (x, y) ∈ generator.graph ↔
        ∀ γ : lineOrdinates, e y γ = (γ.val : ℂ) * e x γ) := by
  refine ⟨s.unitary, ?_, ?_⟩
  · intro f γ
    rw [s.unitary_embed, s.coordinate]
  · intro x y
    exact (generator_graph_in_coordinates _ _ _ s.intertwines x y).trans
      mem_diagonalOperator_graph

/-- Identification holds for the strong generator defined in log coordinates. -/
theorem spectrum_generator (s : Sampling) :
    partialSpectrum generator = Complex.ofReal '' lineOrdinates := by
  rw [← spectrum_lineOrdinates]
  exact spectrum_of_intertwining _ _ s.unitary
    (generator_graph_in_coordinates _ _ _ s.intertwines)

def differentialVector (f : TestVector) : TestVector := differential (asTest f)

/-- On compact test classes the strong generator is minus i times the
derivative in log coordinates. -/
theorem generator_on_tests (s : Sampling) (f : TestVector) :
    (FormCompletion.embed f,
      FormCompletion.embed (differentialVector f)) ∈ generator.graph := by
  unfold generator
  rw [generator_graph_in_coordinates dilation _ s.unitary s.intertwines,
    mem_diagonalOperator_graph, s.unitary_embed, s.unitary_embed]
  intro γ
  rw [s.coordinate, s.coordinate]
  change _ * fourier (differential (asTest f)).val γ.val =
    (γ.val : ℂ) * (_ * fourier (asTest f).val γ.val)
  rw [fourier_differential]
  ring

/-- Match each complex zero to a spectral coordinate using the local
obstruction for its centered xi root. The reverse inclusion follows
from the definition of a critical-line ordinate. -/
theorem generator_zero_locations (s : Sampling) (hwin : WindowTransfer) :
    {z : ℂ | IsNontrivialZetaZero z} =
      (fun z : ℂ => 1 / 2 + Complex.I * z) '' partialSpectrum generator := by
  have locations : {ρ : ℂ | IsNontrivialZetaZero ρ} = pointOnLine '' lineOrdinates := by
    ext ρ
    constructor
    · intro hρ
      have haxis := centeredXi_root_on_axis hwin (centeredXi_zero_of_zeta_zero hρ)
      have hre : ρ.re = 1 / 2 := by
        simpa [Complex.sub_re, sub_eq_zero] using haxis
      have hpoint : pointOnLine ρ.im = ρ := Complex.ext hre.symm rfl
      refine ⟨ρ.im, ?_, hpoint⟩
      change riemannZeta (pointOnLine ρ.im) = 0
      rw [hpoint]
      exact hρ.1
    · rintro ⟨t, ht, rfl⟩
      exact isNontrivialZetaZero_pointOnLine ht
  rw [locations, spectrum_generator s, Set.image_image]
  congr 1
  funext t
  apply Complex.ext <;> simp [pointOnLine, Complex.mul_re, Complex.mul_im]

end Model

/-- The arithmetic sign is derived from the two displayed analytic inputs.
The conclusion identifies the original complex zeros, including their real parts. -/
theorem hilbertPolya_of_windowTransfer (hint : ∀ f g : tests, MeasureTheory.Integrable (archTerm f g))
    (hwin : WindowTransfer) (hef : MixedExplicitFormula) :
    letI : FormLaws := formLaws_of_archIntegrable hint
    letI : Fact Positive := ⟨positive_of_windowTransfer hwin hef⟩
    IsSelfAdjoint generator ∧
      {z : ℂ | IsNontrivialZetaZero z} =
        (fun z : ℂ => 1 / 2 + Complex.I * z) '' partialSpectrum generator := by
  letI : FormLaws := formLaws_of_archIntegrable hint
  letI : Fact Positive := ⟨positive_of_windowTransfer hwin hef⟩
  constructor
  · exact generator_isSelfAdjoint (continuous_test_orbit hint)
  · exact generator_zero_locations
      (sampling_of_parseval (fourierParseval_of_windowTransfer hwin hef)) hwin

/-- The version with the actual prime-side correlations, diverging cutoff
positions and one entire correction per test. -/
theorem hilbertPolya_of_primeCutoff (hint : ∀ f g : tests, MeasureTheory.Integrable (archTerm f g))
    (hc : PrimeCutoffTransfer) (hef : MixedExplicitFormula) :
    letI : FormLaws := formLaws_of_archIntegrable hint
    letI : Fact Positive := ⟨positive_of_windowTransfer (windowTransfer_of_primeCutoff hc) hef⟩
    IsSelfAdjoint generator ∧ {z : ℂ | IsNontrivialZetaZero z} =
        (fun z : ℂ => 1 / 2 + Complex.I * z) '' partialSpectrum generator :=
  hilbertPolya_of_windowTransfer hint (windowTransfer_of_primeCutoff hc) hef

end HilbertPolya.Weil
