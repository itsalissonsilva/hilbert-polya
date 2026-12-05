import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Tactic.Ring

/-! Log 55, equation (2), with the first variable conjugate-linear as in Lean.
All expressions in this file use log coordinates and angular frequency. -/
noncomputable section
open MeasureTheory Complex
open scoped ContDiff

namespace HilbertPolya
namespace Weil

abbrev Signal := ℝ → ℂ

def translate (a : ℝ) (f : Signal) : Signal := fun u => f (u - a)

theorem translate_add (a b : ℝ) (f : Signal) :
    translate (a + b) f = translate a (translate b f) := by
  funext u
  simp only [translate, sub_sub]

def deflate (h : Signal) : Signal :=
  fun u => -deriv (deriv h) u + h u / 4

/-- Complex span of all log-translates of the deflated compact smooth tests. -/
def tests : Submodule ℂ Signal := Submodule.span ℂ
  {f | ∃ (a : ℝ) (h : Signal), ContDiff ℝ ∞ h ∧ HasCompactSupport h ∧
    f = translate a (deflate h)}

def move (a : ℝ) : Signal →ₗ[ℂ] Signal where
  toFun := translate a
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem translate_mem (a : ℝ) {f : Signal} (hf : f ∈ tests) :
    translate a f ∈ tests := by
  change f ∈ tests.comap (move a)
  apply (Submodule.span_le.mpr ?_) hf
  rintro _ ⟨b, h, hs, hc, rfl⟩
  apply Submodule.subset_span
  exact ⟨a + b, h, hs, hc, (translate_add a b (deflate h)).symm⟩

def translateTest (a : ℝ) : tests ≃ₗ[ℂ] tests where
  toFun f := ⟨translate a f.val, translate_mem a f.property⟩
  invFun f := ⟨translate (-a) f.val, translate_mem (-a) f.property⟩
  left_inv f := by ext u; simp [translate]
  right_inv f := by ext u; simp [translate]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def fourier (f : Signal) (ξ : ℝ) : ℂ :=
  ∫ u : ℝ, f u * exp (-I * (ξ : ℂ) * u)

def correlation (f g : Signal) (v : ℝ) : ℂ :=
  ∫ u : ℝ, f u * star (g (u - v))

def archWeight (ξ : ℝ) : ℝ :=
  (digamma (1 / 4 + I * (ξ : ℂ) / 2)).re - Real.log Real.pi

/-- The mixed Weil form. Both orientations of each prime-power jump occur.
The terms at zero and one vanish since the von Mangoldt function does. -/
def form (f g : Signal) : ℂ :=
  (∫ ξ : ℝ, (archWeight ξ : ℂ) * fourier g ξ * star (fourier f ξ) /
    (2 * (Real.pi : ℂ))) -
  ∑' n : ℕ, ((ArithmeticFunction.vonMangoldt n / Real.sqrt n : ℝ) : ℂ) *
    (correlation g f (Real.log n) + correlation g f (-Real.log n))

theorem correlation_translate (a : ℝ) (f g : Signal) (v : ℝ) :
    correlation (translate a f) (translate a g) v = correlation f g v := by
  simp only [correlation, translate]
  convert integral_sub_right_eq_self (fun u : ℝ => f u * star (g (u - v))) a
    (μ := volume) using 2
  funext u
  rw [show u - v - a = u - a - v by ring]

theorem fourier_translate (a : ℝ) (f : Signal) (ξ : ℝ) :
    fourier (translate a f) ξ = fourier f ξ * exp (-I * (ξ : ℂ) * a) := by
  rw [fourier, fourier, ← integral_mul_const]
  let F := fun u : ℝ => f u * exp (-I * (ξ : ℂ) * u) * exp (-I * (ξ : ℂ) * a)
  change _ = ∫ u, F u
  rw [← integral_sub_right_eq_self F a (μ := volume)]
  apply integral_congr_ae
  filter_upwards with u
  simp only [translate, F, mul_assoc, ← Complex.exp_add, Complex.ofReal_sub]
  congr 2
  ring

theorem form_translate (a : ℝ) (f g : Signal) :
    form (translate a f) (translate a g) = form f g := by
  unfold form
  simp only [correlation_translate, fourier_translate, star_mul]
  congr 1
  apply integral_congr_ae
  filter_upwards with ξ
  have h : exp (-I * (ξ : ℂ) * a) * star (exp (-I * (ξ : ℂ) * a)) = 1 := by
    change _ * (starRingEnd ℂ) _ = _
    rw [← Complex.exp_conj, ← Complex.exp_add]
    simp
  rw [show (archWeight ξ : ℂ) * (fourier g ξ * exp (-I * (ξ : ℂ) * a)) *
      (star (exp (-I * (ξ : ℂ) * a)) * star (fourier f ξ)) =
      ((archWeight ξ : ℂ) * fourier g ξ * star (fourier f ξ)) *
        (exp (-I * (ξ : ℂ) * a) * star (exp (-I * (ξ : ℂ) * a))) by ring,
    h, mul_one]

/-- Precise arithmetic positivity statement for the prime form on the test space. -/
def Positive : Prop := ∀ f : tests, 0 ≤ (form f.val f.val).re

end Weil
end HilbertPolya
