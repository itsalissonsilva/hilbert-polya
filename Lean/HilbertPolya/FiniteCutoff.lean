import HilbertPolya.PrimeCutoff
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Function.LocallyIntegrable

noncomputable section
open Complex Filter MeasureTheory Metric Set Topology

namespace HilbertPolya.Weil

private def laplaceKernel (z : ℂ) (t : ℝ) := exp (-z * t)

private def laplaceKernelDeriv (z : ℂ) (t : ℝ) := exp (-z * t) * (-(t : ℂ))

private theorem kernel_deriv (z : ℂ) (t : ℝ) :
    HasDerivAt (fun s => laplaceKernel s t) (laplaceKernelDeriv z t) z := by
  simpa [laplaceKernel, laplaceKernelDeriv] using (((hasDerivAt_id z).neg.mul_const (t : ℂ)).cexp)

private theorem kernel_integrable_iff (B : ℝ → ℂ) (a b : ℝ) (z : ℂ) :
    IntegrableOn (fun t => B t * laplaceKernel z t) (Ioc a b) ↔ IntegrableOn B (Ioc a b) := by
  have cont (s : ℂ) : Continuous (laplaceKernel s) := by unfold laplaceKernel; fun_prop
  constructor
  · intro h
    have key := h.mul_continuousOn_of_subset (cont (-z)).continuousOn
      measurableSet_Ioc isCompact_Icc Ioc_subset_Icc_self
    apply key.congr
    filter_upwards with t
    simp [laplaceKernel, mul_assoc, ← Complex.exp_add]
  · intro h
    exact h.mul_continuousOn_of_subset (cont z).continuousOn
      measurableSet_Ioc isCompact_Icc Ioc_subset_Icc_self

private theorem differentiable_setLaplace (B : ℝ → ℂ) (a b : ℝ) :
    Differentiable ℂ (fun z => ∫ t in Ioc a b, B t * laplaceKernel z t) := by
  by_cases hB : IntegrableOn B (Ioc a b)
  · intro z
    have hF (s : ℂ) := (kernel_integrable_iff B a b s).mpr hB
    have hc : Continuous (fun p : ℂ × ℝ => laplaceKernelDeriv p.1 p.2) := by
      unfold laplaceKernelDeriv
      fun_prop
    obtain ⟨C, hC⟩ := IsCompact.exists_bound_of_continuousOn
      ((isCompact_closedBall z 1).prod (isCompact_Icc (a := a) (b := b))) hc.continuousOn
    have hD := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := volume.restrict (Ioc a b)) (F := fun s t => B t * laplaceKernel s t)
      (F' := fun s t => B t * laplaceKernelDeriv s t) (bound := fun t => ‖B t‖ * C)
      (Metric.ball_mem_nhds z zero_lt_one)
      (Eventually.of_forall fun s => (hF s).aestronglyMeasurable) (hF z)
      (hB.aestronglyMeasurable.mul (show Continuous (laplaceKernelDeriv z) by
        unfold laplaceKernelDeriv; fun_prop).aestronglyMeasurable)
      (ae_restrict_of_forall_mem measurableSet_Ioc (fun t ht s hs => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hC (s,t) ⟨ball_subset_closedBall hs,
          Ioc_subset_Icc_self ht⟩) (norm_nonneg _)))
      (hB.norm.mul_const C)
      (Eventually.of_forall fun t s _ => (kernel_deriv s t).const_mul (B t))
    exact hD.2.differentiableAt
  · have hz (s : ℂ) : (∫ t in Ioc a b, B t * laplaceKernel s t) = 0 :=
      integral_undef (fun hi => hB ((kernel_integrable_iff B a b s).mp hi))
    simpa only [hz] using (differentiable_const (𝕜 := ℂ) (c := (0 : ℂ)))

/-- Every finite Laplace cutoff is entire. This includes the zero value assigned
by the Bochner integral if the input is not integrable on the oriented interval. -/
theorem differentiable_finiteLaplace (B : ℝ → ℂ) (a b : ℝ) :
    Differentiable ℂ (fun z : ℂ => ∫ t in a..b, B t * exp (-z * t)) := by
  exact (differentiable_setLaplace B a b).sub (differentiable_setLaplace B b a)

theorem differentiable_primeCutoff (f : tests) (T : ℝ) : Differentiable ℂ (primeCutoff f T) :=
  differentiable_finiteLaplace (fun t => (primeCorrelation f t : ℂ)) 0 T

end HilbertPolya.Weil
