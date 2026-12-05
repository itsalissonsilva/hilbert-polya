import HilbertPolya.XiDiskProduct
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Tactic.LinearCombination

noncomputable section
open Complex Metric Set Filter
open scoped Topology
namespace HilbertPolya.Weil

/-- The finite canonical-decomposition log derivative on the actual fixed
disk. The index and its multiplicity are those of the original centered xi. -/
theorem fixedCenterXi_disk_logDeriv {R : ℝ} (hR : 0 < R) {g : ℂ → ℂ}
    (D : ECanonicalDecomp fixedCenterXi g R) (hbd : ∀ v ∈ sphere (0:ℂ) R, fixedCenterXi v ≠ 0)
    {z : ℂ} (hz : z ∈ ball 0 R) (hfn : fixedCenterXi z ≠ 0) :
    logDeriv fixedCenterXi z = logDeriv g z - ∑ w ∈ diskRoots (1/2) R,
      (analyticOrderNatAt centeredXi w : ℂ) * logDeriv (canonicalFactor R (w-1/2)) z := by
  classical
  let S := diskRoots (1/2) R
  let F := fun (w t : ℂ) => (canonicalFactor R (w-1/2) t)^(analyticOrderNatAt centeredXi w)
  let P := fun t : ℂ => ∏ w ∈ S, F w t
  have hne (w : ℂ) (hw : w ∈ S) : z ≠ w-1/2 := by
    rintro rfl
    apply hfn
    rw [fixedCenterXi,show 1/2+(w-1/2) = w by ring]
    exact ((mem_diskRoots _ _ _).mp hw).2
  have hdf (w : ℂ) (hw : w ∈ S) : DifferentiableAt ℂ (canonicalFactor R (w-1/2)) z :=
    (analyticOnNhd_canonicalFactor _ _ z (hne w hw)).differentiableAt
  have hf (w : ℂ) (hw : w ∈ S) : F w z ≠ 0 := pow_ne_zero _
    (canonicalFactor_ne_zero (shifted_disk_root_inside hbd hw) (ball_subset_closedBall hz) (hne w hw))
  have hd (w : ℂ) (hw : w ∈ S) : DifferentiableAt ℂ (F w) z := (hdf w hw).pow _
  have hp : P z ≠ 0 := Finset.prod_ne_zero_iff.mpr hf
  have hdp : DifferentiableAt ℂ P z := DifferentiableAt.fun_finsetProd hd
  have heq : g =ᶠ[𝓝 z] fun t => P t * fixedCenterXi t := by
    filter_upwards [isOpen_ball.mem_nhds hz,
      differentiable_fixedCenterXi.continuous.continuousAt.eventually_ne hfn] with t ht hft
    exact fixedCenterXi_disk_product_at hR D hbd (ball_subset_closedBall ht) hft
  have hlog := (logDeriv_congr_nhds heq).self_of_nhds
  rw [logDeriv_fun_mul (f := P) (g := fixedCenterXi) z hp hfn hdp (differentiable_fixedCenterXi z)] at hlog
  have hprod : logDeriv P z = ∑ w ∈ S, (analyticOrderNatAt centeredXi w : ℂ) *
      logDeriv (canonicalFactor R (w-1/2)) z := by
    rw [show P = (fun t => ∏ w ∈ S, F w t) from rfl,logDeriv_fun_prod (s := S) (f := F) hf hd]
    apply Finset.sum_congr rfl
    intro w hw
    exact logDeriv_fun_pow (hdf w hw) _
  rw [hprod] at hlog
  linear_combination -hlog

end HilbertPolya.Weil
