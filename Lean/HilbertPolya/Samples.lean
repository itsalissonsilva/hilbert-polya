import HilbertPolya.ZeroDetection
import HilbertPolya.TestFourier
import HilbertPolya.Diagonal

noncomputable section
namespace HilbertPolya.Weil

/-- Square-root multiplicity converts the weighted Fourier coordinate to
ordinary ℓ². The index consists of distinct signed ordinates. -/
def sample (f : tests) (γ : lineOrdinates) : ℂ :=
  (Real.sqrt (zeroMultiplicity γ) : ℂ) * fourier f.val γ.val

theorem sample_norm_sq (f : tests) (γ : lineOrdinates) :
    ‖sample f γ‖ ^ 2 = (zeroMultiplicity γ : ℝ) * ‖fourier f.val γ.val‖ ^ 2 := by
  simp [sample, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (Nat.cast_nonneg _)]

def FourierParseval : Prop := ∀ f : tests,
  HasSum (fun γ : lineOrdinates => ‖sample f γ‖ ^ 2) (form f.val f.val).re

def samplesLinear (hp : FourierParseval) : tests →ₗ[ℂ] HilbertSeq lineOrdinates where
  toFun f := ⟨sample f, memℓp_gen (by simpa using (hp f).summable)⟩
  map_add' f g := by
    apply lp.ext
    funext γ
    change _ * (fourierAt γ.val (f + g)) = _ * (fourierAt γ.val f) + _ * (fourierAt γ.val g)
    rw [map_add, mul_add]
  map_smul' c f := by
    apply lp.ext
    funext γ
    change _ * (fourierAt γ.val (c • f)) = c * (_ * (fourierAt γ.val f))
    rw [map_smul]
    change _ * (c * _) = _
    ring

theorem samplesLinear_norm_sq (hp : FourierParseval) (f : tests) :
    ‖samplesLinear hp f‖ ^ 2 = (form f.val f.val).re := by
  have eqn := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ENNReal).toReal) (samplesLinear hp f)
  calc
    _ = ∑' γ : lineOrdinates, ‖sample f γ‖ ^ 2 := by simpa [samplesLinear] using eqn
    _ = _ := (hp f).tsum_eq

end HilbertPolya.Weil
