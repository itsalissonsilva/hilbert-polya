import HilbertPolya.CausalConvolution
import Mathlib.Analysis.Calculus.ParametricIntegral

noncomputable section
open Complex Filter MeasureTheory Set
open scoped Topology
namespace HilbertPolya.Weil.CutoffEstimate

def weighted (g : ℝ → ℝ) (z : ℂ) (t : ℝ) : ℂ := (g t : ℂ) * exp (-z*t)

theorem weight_norm_le (z : ℂ) (t : ℝ) :
    ‖exp (-z * t)‖ ≤ Real.exp (‖z‖ * |t|) := by
  rw [Complex.norm_exp]
  apply Real.exp_le_exp.mpr
  exact (Complex.re_le_norm _).trans_eq (by simp)

theorem integrable_weighted {g : ℝ → ℝ} (hm : Measurable g)
    (hg : ∀ c : ℝ, ∃ A ≥ (0 : ℝ), ∀ t : ℝ, |g t| ≤ A * Real.exp (-(c*|t|))) (z : ℂ) :
    Integrable (weighted g z) := by
  obtain ⟨A,hA,ha⟩ := hg (‖z‖+1)
  apply (integrable_exp_neg_abs.const_mul A).mono' (by unfold weighted; fun_prop)
  filter_upwards with t
  rw [weighted, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  calc
    _ ≤ (A*Real.exp (-((‖z‖+1)*|t|))) * Real.exp (‖z‖*|t|) :=
      mul_le_mul (ha t) (weight_norm_le z t) (norm_nonneg _) (mul_nonneg hA (Real.exp_pos _).le)
    _ = A*Real.exp (-|t|) := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring

/-- Exponential decay at every rate gives an entire bilateral transform.
The uniform derivative majorant on the unit disk is integrable. -/
theorem hasDerivAt_weighted_transform {g : ℝ → ℝ} (hm : Measurable g)
    (hg : ∀ c : ℝ, ∃ A ≥ (0 : ℝ), ∀ t : ℝ, |g t| ≤ A * Real.exp (-(c*|t|))) (z : ℂ) :
    HasDerivAt (fun s => ∫ t, weighted g s t) (∫ t : ℝ, weighted g z t * -(t : ℂ)) z := by
  let F' := fun (s : ℂ) (t : ℝ) => weighted g s t * -(t : ℂ)
  obtain ⟨A,hA,ha⟩ := hg (‖z‖+3)
  have hb (t : ℝ) (s : ℂ) (hs : s ∈ Metric.ball z 1) : ‖F' s t‖ ≤ A * Real.exp (-|t|) := by
    have hdist : ‖s-z‖ < 1 := by simpa only [Metric.mem_ball, dist_eq_norm] using hs
    have hs' : ‖s‖ ≤ ‖z‖ + 1 := by
      have := norm_add_le (s-z) z
      rw [sub_add_cancel] at this
      linarith
    have ht : |t| ≤ Real.exp |t| := by linarith [Real.add_one_le_exp |t|]
    simp only [F', weighted, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
    calc
      _ ≤ (A * Real.exp (-((‖z‖+3)*|t|)) * Real.exp ((‖z‖+1)*|t|)) * Real.exp |t| := by
        apply mul_le_mul _ ht (abs_nonneg _) (by positivity)
        apply mul_le_mul (ha t) _ (norm_nonneg _) (by positivity)
        exact (weight_norm_le _ _).trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hs' (abs_nonneg _)))
      _ = A * Real.exp (-|t|) := by
        simp only [mul_assoc, ← Real.exp_add]
        congr 2
        ring
  have hd (t : ℝ) (s : ℂ) : HasDerivAt (fun q => weighted g q t) (F' s t) s := by
    simpa [weighted, F', mul_assoc] using
      (((hasDerivAt_id' s).neg.mul_const (t : ℂ)).cexp.const_mul (g t : ℂ))
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds z (by norm_num : (0 : ℝ) < 1))
    (Eventually.of_forall fun w => (integrable_weighted hm hg w).aestronglyMeasurable)
    (integrable_weighted hm hg z) (show AEStronglyMeasurable (F' z) volume from by
      dsimp [F', weighted]; fun_prop) (ae_of_all _ hb) (integrable_exp_neg_abs.const_mul A)
    (ae_of_all _ fun t s _ => hd t s)).2

theorem differentiable_weighted_transform {g : ℝ → ℝ} (hm : Measurable g)
    (hg : ∀ c : ℝ, ∃ A ≥ (0 : ℝ), ∀ t : ℝ, |g t| ≤ A * Real.exp (-(c*|t|))) :
    Differentiable ℂ (fun z => ∫ t, weighted g z t) :=
  fun z => (hasDerivAt_weighted_transform hm hg z).differentiableAt

def thetaTransform (z : ℂ) : ℂ := ∫ t, weighted theta z t
def causalTransform (f : tests) (z : ℂ) : ℂ := ∫ t, weighted (causalKernel f) z t

theorem differentiable_thetaTransform : Differentiable ℂ thetaTransform :=
  differentiable_weighted_transform measurable_theta theta_exp_bound

theorem deriv_thetaTransform (z : ℂ) :
    deriv thetaTransform z = laplace (fun t : ℝ => (-(t : ℂ)) * (theta t : ℂ)) z := by
  rw [show deriv thetaTransform z = ∫ t : ℝ, weighted theta z t * -(t : ℂ) from
    (hasDerivAt_weighted_transform measurable_theta theta_exp_bound z).deriv]
  apply integral_congr_ae
  filter_upwards with t
  unfold weighted
  ring

theorem differentiable_causalTransform (f : tests) (href : ReflectedCausal f) :
    Differentiable ℂ (causalTransform f) :=
  differentiable_weighted_transform (measurable_causalKernel f) (causal_exp_bound f href)

end HilbertPolya.Weil.CutoffEstimate
