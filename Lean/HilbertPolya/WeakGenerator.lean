import HilbertPolya.OrbitIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.LinearCombination

/-! Recovering a strong orbit derivative from the integrated adjoint identity. -/

noncomputable section
open MeasureTheory
open scoped ComplexConjugate

namespace HilbertPolya

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem hasDerivAt_of_weakOrbit (U : ℝ → H ≃ₗᵢ[ℂ] H)
    (h0 : ∀ x, U 0 x = x) (hadd : ∀ s t x, U (s + t) x = U s (U t x))
    (hcont : ∀ x, Continuous (fun t => U t x)) (y z : H)
    (h : ∀ (x : H) (t : ℝ), inner ℂ (Complex.I • (U t x - x)) y =
      inner ℂ (orbitIntegral U x t) z) :
    HasDerivAt (fun t : ℝ => U t y) ((-Complex.I) • z) 0 := by
  have moveOrbit (s : ℝ) (v w : H) : inner ℂ (U s v) w = inner ℂ v (U (-s) w) := by
    have hinv : U s (U (-s) w) = w := by rw [← hadd, add_neg_cancel, h0]
    exact (congrArg (inner ℂ (U s v)) hinv.symm).trans ((U s).inner_map_map v (U (-s) w))
  have integralRight (v w : H) (t : ℝ) :
      (∫ s in 0..t, inner ℂ v (U s w)) = inner ℂ v (orbitIntegral U w t) :=
    (innerSL ℂ v).intervalIntegral_comp_comm ((hcont w).intervalIntegrable 0 t)
  have reflected (x : H) (t : ℝ) :
      inner ℂ (orbitIntegral U x (-t)) z = -inner ℂ x (orbitIntegral U z t) := by
    calc
      _ = conj (∫ s in 0..(-t), inner ℂ z (U s x)) := by
        rw [integralRight, inner_conj_symm]
      _ = ∫ s in 0..(-t), conj (inner ℂ z (U s x)) := by
        symm
        exact (RCLike.conjLIE (K := ℂ)).toLinearIsometry.toContinuousLinearMap.intervalIntegral_comp_comm
          (((innerSL ℂ z).continuous.comp (hcont x)).intervalIntegrable (μ := volume) 0 (-t))
      _ = ∫ s in 0..(-t), inner ℂ x (U (-s) z) := by
        apply intervalIntegral.integral_congr
        intro s _
        exact (inner_conj_symm (𝕜 := ℂ) (U s x) z).trans (moveOrbit s x z)
      _ = ∫ s in t..0, inner ℂ x (U s z) := by
        simpa only [neg_neg, neg_zero] using
          (intervalIntegral.integral_comp_neg (a := 0) (b := -t) (fun s => inner ℂ x (U s z)))
      _ = -inner ℂ x (orbitIntegral U z t) := by
        rw [intervalIntegral.integral_symm, integralRight]
  have orbitEq (t : ℝ) : U t y = y - Complex.I • orbitIntegral U z t := by
    apply ext_inner_left ℂ
    intro x
    have hw := h x (-t)
    rw [inner_smul_left, inner_sub_left, Complex.conj_I, moveOrbit, neg_neg, reflected] at hw
    have hm := congrArg (fun c : ℂ => Complex.I * c) hw
    change Complex.I * (-Complex.I * _) = Complex.I * (-_) at hm
    rw [← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul, mul_neg] at hm
    rw [inner_sub_right, inner_smul_right]
    linear_combination hm
  rw [show (fun t : ℝ => U t y) = (fun t => y - Complex.I • orbitIntegral U z t) from funext orbitEq]
  simpa only [neg_smul, Pi.smul_apply] using
    ((orbitIntegral_hasDerivAt_zero U h0 hcont z).const_smul Complex.I).const_sub y

end HilbertPolya
