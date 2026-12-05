import HilbertPolya.CausalTransform
import Mathlib.Analysis.Fourier.Inversion

noncomputable section
open Complex Filter MeasureTheory Set
open scoped FourierTransform
namespace HilbertPolya.Weil.CutoffEstimate

def damp (g : Signal) (z : ℂ) (t : ℝ) := g t * exp (-z*t)

theorem vertical_fourier (g : Signal) (b ξ : ℝ) :
    𝓕 (damp g b) ξ = laplace g (b + (2*Real.pi*ξ : ℝ) * I) := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  apply integral_congr_ae
  filter_upwards with t
  change exp (((-2*Real.pi*t*ξ : ℝ) : ℂ)*I) * (g t * exp (-(b : ℂ)*t)) = _
  rw [mul_left_comm, ← Complex.exp_add]
  congr 2
  push_cast
  ring

/-- Inversion on a single vertical line suffices. Only the damped functions
must be continuous and integrable. Their difference has zero Fourier
transform, so Fourier inversion requires no additional regularity. -/
theorem eq_of_laplace_line (F G : Signal) (b : ℝ)
    (hF : Continuous (damp F b)) (hG : Continuous (damp G b))
    (hiF : ∀ z : ℂ, z.re = b → Integrable (damp F z))
    (hiG : ∀ z : ℂ, z.re = b → Integrable (damp G z))
    (heq : ∀ z : ℂ, z.re = b → laplace F z = laplace G z) : F = G := by
  let v := damp (F - G) (b : ℂ)
  have hv : v = damp F b - damp G b := by funext t; simp [v, damp, sub_mul]
  have hi : Integrable v := by rw [hv]; exact (hiF b rfl).sub (hiG b rfl)
  have hcont : Continuous v := by rw [hv]; exact hF.sub hG
  have hhat : 𝓕 v = 0 := by
    funext ξ
    change 𝓕 (damp (F-G) b) ξ = 0
    rw [vertical_fourier]
    let z : ℂ := b + (2*Real.pi*ξ : ℝ)*I
    have hz : z.re = b := by simp [z]
    change (∫ t : ℝ, (F t - G t) * exp (-z*t)) = 0
    simp_rw [sub_mul]
    change (∫ t : ℝ, damp F z t - damp G z t) = 0
    rw [integral_sub (hiF z hz) (hiG z hz)]
    exact sub_eq_zero.mpr (heq z hz)
  have hFi : Integrable (𝓕 v) := by rw [hhat]; exact integrable_zero ..
  have hinv := hcont.fourierInv_fourier_eq hi hFi
  rw [hhat] at hinv
  funext t
  have hh := congrFun hinv t
  rw [Real.fourierInv_eq] at hh
  simp only [Pi.zero_apply, smul_zero, integral_zero] at hh
  change 0 = (F t-G t) * exp (-(b : ℂ)*t) at hh
  exact sub_eq_zero.mp ((mul_eq_zero.mp hh.symm).resolve_right (exp_ne_zero _))

def signalConv (g h : Signal) : Signal := convolution g h (ContinuousLinearMap.mul ℂ ℂ) volume

theorem damp_convolution (g h : Signal) (z : ℂ) :
    damp (signalConv g h) z = signalConv (damp g z) (damp h z) := by
  funext t
  change (∫ u : ℝ, g u * h (t-u)) * exp (-z*t) = ∫ u : ℝ, damp g z u * damp h z (t-u)
  rw [← integral_mul_const]
  apply integral_congr_ae
  filter_upwards with u
  have he : exp (-z*t) = exp (-z*u) * exp (-z*((t-u : ℝ) : ℂ)) := by
    rw [← Complex.exp_add, Complex.ofReal_sub]
    congr 1
    ring
  rw [he]
  dsimp [damp]
  ring

theorem laplace_convolution (g h : Signal) (z : ℂ)
    (hI : Integrable (damp g z)) (hJ : Integrable (damp h z)) :
    Integrable (damp (signalConv g h) z) ∧ laplace (signalConv g h) z = laplace g z * laplace h z := by
  change Integrable (damp (signalConv g h) z) ∧ (∫ t, damp (signalConv g h) z t) = _
  rw [damp_convolution]
  exact ⟨hI.integrable_convolution (ContinuousLinearMap.mul ℂ ℂ) hJ,
    integral_convolution (ContinuousLinearMap.mul ℂ ℂ) hI hJ⟩

theorem continuous_damped_convolution (g h : Signal) (z : ℂ)
    (hI : Integrable (damp g z)) (hC : Continuous (damp h z))
    (hB : BddAbove (range (fun t => ‖damp h z t‖))) :
    Continuous (damp (signalConv g h) z) := by
  rw [damp_convolution]
  exact hB.continuous_convolution_right_of_integrable (ContinuousLinearMap.mul ℂ ℂ) hI hC

end HilbertPolya.Weil.CutoffEstimate
