import HilbertPolya.ThetaDifferential
import HilbertPolya.ThetaMellin
import HilbertPolya.CausalTransform
import Mathlib.Analysis.Calculus.FDeriv.Analytic

noncomputable section
open Complex MeasureTheory Filter Set
open scoped Topology
namespace HilbertPolya.Weil
open CutoffEstimate

private theorem reflect_decay {g : ℝ → ℝ} (h : ∀ t > 0, |g t| ≤ theta t) (c : ℝ) :
    ∃ A ≥ (0:ℝ), ∀ t : ℝ, |g (|t|)| ≤ A * Real.exp (-(c*|t|)) := by
  obtain ⟨A, hA, hb⟩ := theta_exp_bound c
  refine ⟨max A |g 0|, hA.trans (le_max_left ..), fun t => ?_⟩
  rcases eq_or_ne t 0 with rfl | ht
  · simpa using le_max_right A |g 0|
  · have bound : |theta (|t|)| ≤ A * Real.exp (-(c*|t|)) := by
      simpa only [abs_abs] using hb |t|
    exact (h _ (abs_pos.mpr ht)).trans ((le_abs_self _).trans
      (bound.trans (mul_le_mul_of_nonneg_right (le_max_left ..) (Real.exp_pos _).le)))

private theorem weighted_tends_zero {g : ℝ → ℝ} (h : ∀ t > 0, |g t| ≤ theta t) (z : ℂ) :
    Tendsto (weighted g z) atTop (𝓝 0) := by
  obtain ⟨A,hA,hb⟩ := reflect_decay h (‖z‖+1)
  refine squeeze_zero_norm' ?_ (show Tendsto (fun t : ℝ => A*Real.exp (-t)) atTop (𝓝 0) from ?_)
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    have bound := hb t
    rw [abs_of_pos ht] at bound
    rw [weighted, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc
      _ ≤ (A*Real.exp (-((‖z‖+1)*t))) * Real.exp (‖z‖*t) :=
        mul_le_mul bound (by simpa [abs_of_pos ht] using weight_norm_le z t)
          (norm_nonneg _) (mul_nonneg hA (Real.exp_pos _).le)
      _ = A * Real.exp (-t) := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  · simpa using (tendsto_const_nhds (x := A)).mul Real.tendsto_exp_neg_atTop_nhds_zero

private abbrev P := thetaPrimitive
private def Ipos (g : ℝ → ℝ) (z : ℂ) := ∫ t in Ioi (0:ℝ), weighted g z t

private theorem half_identity (z : ℂ) :
    Ipos theta z + (1/4-z^2)*Ipos P z = -((deriv P (0:ℝ) : ℝ) : ℂ)-z*P 0 := by
  let F (t : ℝ) := (((deriv P t : ℝ) : ℂ)+z*P t)*Complex.exp (-z*t)
  let V (t : ℝ) := weighted theta z t + (1/4-z^2)*weighted P z t
  have hc : ContinuousWithinAt F (Ici 0) 0 := by
    have hp := (analyticAt_thetaPrimitive 0).continuousAt
    have hd := (analyticAt_thetaPrimitive 0).deriv.continuousAt
    dsimp only [F]
    fun_prop (disch := assumption)
  have hv (t : ℝ) (ht : t ∈ Ioi 0) : HasDerivAt F (V t) t := by
    have hp := (differentiable_thetaPrimitive t).hasDerivAt.ofReal_comp
    have hd := (thetaPrimitive_second ht).ofReal_comp
    have he := (((hasDerivAt_id t).ofReal_comp).const_mul (-z)).cexp
    have H := (hd.add (hp.const_mul z)).mul he
    convert H using 1 <;> first | rfl | (funext x; rfl) |
      (simp only [V, weighted, Pi.add_apply, id_eq]; push_cast; ring)
  have htheta := (integrable_weighted measurable_theta theta_exp_bound z).integrableOn (s := Ioi (0:ℝ))
  have hpfull := integrable_weighted
    (differentiable_thetaPrimitive.continuous.measurable.comp continuous_abs.measurable)
    (reflect_decay (fun t ht => (thetaPrimitive_bounds ht).1)) z
  have hpint : IntegrableOn (weighted P z) (Ioi 0) := hpfull.integrableOn.congr_fun
    (fun t (ht : 0 < t) => by simp [weighted, abs_of_pos ht]) measurableSet_Ioi
  have hV : IntegrableOn V (Ioi 0) := htheta.add (hpint.const_mul _)
  have hlim : Tendsto F atTop (𝓝 0) := by
    have h1 := weighted_tends_zero (g := deriv P) (fun t ht => (thetaPrimitive_bounds ht).2) z
    have h2 := weighted_tends_zero (g := P) (fun t ht => (thetaPrimitive_bounds ht).1) z
    simpa [F, weighted, add_mul, mul_assoc] using h1.add ((tendsto_const_nhds (x := z)).mul h2)
  have he := integral_Ioi_of_hasDerivAt_of_tendsto hc hv hV hlim
  change (∫ t in Ioi (0:ℝ), weighted theta z t + (1/4-z^2)*weighted P z t) = 0-F 0 at he
  rw [integral_add htheta (hpint.const_mul _), integral_const_mul] at he
  simpa [Ipos, F, sub_eq_add_neg, neg_add, add_comm] using he

private theorem fold_integral (g : ℝ → ℝ) (z : ℂ)
    (h : Integrable (weighted (fun t => g |t|) z)) :
    (∫ t, weighted (fun u => g |u|) z t) = Ipos g z + Ipos g (-z) := by
  let F := weighted (fun t => g |t|) z
  have hs := intervalIntegral.integral_Iic_add_Ioi (b := (0:ℝ)) h.integrableOn h.integrableOn
  have hp : (∫ t in Ioi (0:ℝ), F t) = Ipos g z := by
    apply setIntegral_congr_fun measurableSet_Ioi
    exact fun t (ht : 0 < t) => by simp [F, weighted, abs_of_pos ht]
  have hn : (∫ t in Iic (0:ℝ), F t) = Ipos g (-z) := by
    rw [← neg_zero, ← integral_comp_neg_Ioi 0 F]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t (ht : 0 < t)
    simp [F, weighted, abs_of_pos ht]
  change (∫ t in Iic (0:ℝ), F t) + (∫ t in Ioi (0:ℝ), F t) = _ at hs
  rw [hn, hp, add_comm] at hs
  exact hs.symm

/-- The bilateral Laplace transform of the actual arithmetic kernel, with
the boundary constant fixed by the derivative of the modular primitive. -/
theorem thetaTransform_eq_centeredXi : thetaTransform = centeredXi := by
  funext z
  have heven : (fun t : ℝ => theta |t|) = theta := by
    funext t; simp only [theta, abs_abs]
  have ht := fold_integral theta z (by rw [heven]; exact integrable_weighted measurable_theta theta_exp_bound z)
  rw [heven] at ht
  have hp := fold_integral P z (integrable_weighted
    (differentiable_thetaPrimitive.continuous.measurable.comp continuous_abs.measurable)
    (reflect_decay fun t ht => (thetaPrimitive_bounds ht).1) z)
  have hm := completedZeta₀_eq_thetaPrimitive (1/2-z)
  have hr : (∫ t : ℝ, Complex.exp ((t:ℂ)*(1/2-z-1/2)) * P |t|) =
      ∫ t, weighted (fun u => P |u|) z t := by
    congr 1; funext t
    rw [weighted, mul_comm (P |t| : ℂ)]
    congr 2; ring
  rw [hr, hp, show (1/2-z:ℂ) = 1-(1/2+z) by ring, completedRiemannZeta₀_one_sub] at hm
  rw [thetaTransform, ht, centeredXi, hm]
  have h1 := half_identity z
  have h2 := half_identity (-z)
  rw [deriv_thetaPrimitive_zero] at h1 h2
  push_cast at h1 h2
  linear_combination h1 + h2

end HilbertPolya.Weil
