import Mathlib.NumberTheory.LSeries.HurwitzZetaEven
import Mathlib.NumberTheory.ModularForms.JacobiTheta.OneVariable
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The unreflected theta primitive in logarithmic coordinates. The modular
identity determines its boundary derivative, which gives the boundary term
when transferring the second derivative to the Laplace test. -/

noncomputable section
open Complex HurwitzZeta

namespace HilbertPolya.Weil

def thetaPrimitive (t : ℝ) : ℝ :=
  Real.exp (t/2) * (evenKernel 0 (Real.exp (2*t)) - 1) / 2

theorem thetaPrimitive_hasSum (t : ℝ) :
    HasSum (fun n : ℕ => Real.exp (t/2) *
      Real.exp (-Real.pi*((n:ℝ)+1)^2*Real.exp (2*t))) (thetaPrimitive t) := by
  have h := (hasSum_nat_cosKernel₀ 0 (Real.exp_pos (2*t))).mul_left (Real.exp (t/2)/2)
  simp only [mul_zero, zero_mul, Real.cos_zero, mul_one] at h
  rw [AddCircle.coe_zero, ← evenKernel_eq_cosKernel_of_zero] at h
  convert h using 1
  · funext n
    ring
  · unfold thetaPrimitive
    ring

theorem thetaPrimitive_reflect (t : ℝ) :
    thetaPrimitive (-t) = thetaPrimitive t + Real.sinh (t/2) := by
  have he : Real.exp (2 * -t) ^ (1 / 2 : ℝ) = Real.exp (-t) := by
    rw [← Real.exp_mul]; congr 1; ring
  have hf := evenKernel_functional_equation 0 (Real.exp (2 * -t))
  rw [← evenKernel_eq_cosKernel_of_zero, he,
    show 2 * -t = -(2*t) by ring, Real.exp_neg, Real.exp_neg] at hf
  simp only [one_div, inv_inv] at hf
  have hd : Real.exp t = Real.exp (t/2)^2 := by rw [← Real.exp_nat_mul]; congr 1; ring
  unfold thetaPrimitive
  rw [show 2 * -t = -(2*t) by ring, Real.exp_neg, hf, Real.sinh_eq, neg_div, Real.exp_neg, hd]
  field_simp
  <;> ring

private theorem differentiableAt_evenKernel_exp (t : ℝ) :
    DifferentiableAt ℝ (fun u : ℝ => evenKernel 0 (Real.exp (2*u))) t := by
  have eqn (x : ℝ) : evenKernel 0 x = (jacobiTheta (I * (x:ℂ))).re := by
    have h := evenKernel_def 0 x
    simpa [jacobiTheta_eq_jacobiTheta₂] using congrArg Complex.re h
  simp_rw [eqn]
  have harg : 0 < (I * ((Real.exp (2*t) : ℝ) : ℂ)).im := by
    rw [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, zero_mul,
      one_mul, zero_add]
    exact Real.exp_pos _
  have hh : DifferentiableAt ℝ jacobiTheta (I * ((Real.exp (2*t) : ℝ) : ℂ)) :=
    (differentiableAt_jacobiTheta harg).restrictScalars ℝ
  have hinner : DifferentiableAt ℝ (fun u : ℝ => I * ((Real.exp (2*u) : ℝ) : ℂ)) t := by fun_prop
  have hg : DifferentiableAt ℝ (jacobiTheta ∘ fun u : ℝ => I * ((Real.exp (2*u) : ℝ) : ℂ)) t :=
    hh.comp t hinner
  exact Complex.reCLM.differentiableAt.comp t hg

theorem differentiable_thetaPrimitive : Differentiable ℝ thetaPrimitive := by
  intro t
  unfold thetaPrimitive
  have h : DifferentiableAt ℝ (fun u : ℝ => Real.exp (u/2)) t := by fun_prop
  exact (h.mul ((differentiableAt_evenKernel_exp t).sub_const 1)).div_const _

theorem analyticAt_thetaPrimitive (t : ℝ) : AnalyticAt ℝ thetaPrimitive t := by
  have hh : DifferentiableOn ℂ jacobiTheta {z : ℂ | 0 < z.im} :=
    fun _ hz => (differentiableAt_jacobiTheta hz).differentiableWithinAt
  let j (u : ℝ) := I * ((Real.exp (2*u) : ℝ) : ℂ)
  have hpos : 0 < (j t).im := by simpa only [j, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, zero_mul, one_mul, zero_add] using Real.exp_pos (2*t)
  have harg : AnalyticAt ℝ (fun u : ℝ => Real.exp (2*u)) t := by fun_prop
  have hj : AnalyticAt ℝ j t :=
    analyticAt_const.mul ((Complex.ofRealCLM.analyticAt _).comp harg)
  have hf : AnalyticAt ℝ (jacobiTheta ∘ j) t :=
    (hh.analyticAt ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds hpos)).restrictScalars.comp hj
  have hreal := (Complex.reCLM.analyticAt _).comp hf
  have eqn (u : ℝ) : evenKernel 0 (Real.exp (2*u)) = (jacobiTheta (j u)).re := by
    simpa [j, jacobiTheta_eq_jacobiTheta₂] using congrArg Complex.re (evenKernel_def 0 (Real.exp (2*u)))
  unfold thetaPrimitive
  simp_rw [eqn]
  have hr : AnalyticAt ℝ (fun u => (jacobiTheta (j u)).re) t := hreal
  have he : AnalyticAt ℝ (fun u : ℝ => Real.exp (u/2)) t := by fun_prop
  exact (he.mul (hr.sub analyticAt_const)).div analyticAt_const (by norm_num)

theorem deriv_thetaPrimitive_zero : deriv thetaPrimitive 0 = -1/4 := by
  have hp := (differentiable_thetaPrimitive 0).hasDerivAt
  have hl := (differentiable_thetaPrimitive (-(0:ℝ))).hasDerivAt.comp 0 (hasDerivAt_neg 0)
  have hs := (Real.hasDerivAt_sinh ((0:ℝ)/2)).comp 0 ((hasDerivAt_id (0:ℝ)).div_const 2)
  have hr := hp.add hs
  have eqn : (fun t : ℝ => thetaPrimitive (-t)) =
      (fun t : ℝ => thetaPrimitive t + Real.sinh (t/2)) := funext thetaPrimitive_reflect
  have a : HasDerivAt (fun t : ℝ => thetaPrimitive (-t)) _ 0 := hl
  rw [eqn] at a
  have bnd := a.unique hr
  norm_num at bnd
  linarith

end HilbertPolya.Weil
