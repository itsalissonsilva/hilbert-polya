import HilbertPolya.ThetaDisk
import HilbertPolya.WeilResidues
import Mathlib.Analysis.Complex.JensenFormula

noncomputable section
open Complex Metric Set
open scoped BigOperators
namespace HilbertPolya.Weil

/-- Genuine analytic multiplicities in a disk centered at the regular
point corresponding to s = 1. -/
def xiDiskCount (R : ℝ) : ℕ :=
  ∑ w ∈ diskRoots (1/2) R, analyticOrderNatAt centeredXi w

private theorem xi_disk_divisor (R : ℝ) :
    ∑ᶠ w, MeromorphicOn.divisor centeredXi (closedBall (1/2) R) w =
      (xiDiskCount R : ℤ) := by
  classical
  let K := closedBall (1/2 : ℂ) R
  have ha : AnalyticOnNhd ℂ centeredXi K := fun w _ => differentiable_centeredXi.analyticAt w
  let D := MeromorphicOn.divisor centeredXi K
  have hin (w : ℂ) (hw : w ∈ K) : D w = (analyticOrderNatAt centeredXi w : ℤ) := by
    rw [show D w = _ from MeromorphicOn.AnalyticOnNhd.divisor_apply ha hw]
    by_cases h : centeredXi w = 0
    · obtain ⟨n, hn⟩ := order_at_root h
      have he : analyticOrderAt centeredXi w = ((n+1 : ℕ) : ℕ∞) := by
        simpa only [Nat.cast_add, Nat.cast_one] using hn
      rw [analyticOrderNatAt, he] <;> rfl
    · simp [analyticOrderNatAt, (ha w hw).analyticOrderAt_eq_zero.mpr h]
  have hfin : Function.support D ⊆ (diskRoots (1/2) R : Set ℂ) := by
    intro w hw
    have hK := D.supportWithinDomain hw
    have hzero : centeredXi w = 0 := by
      by_contra hn
      apply hw
      simp [hin w hK, analyticOrderNatAt, (ha w hK).analyticOrderAt_eq_zero.mpr hn]
    exact (mem_diskRoots _ _ _).mpr ⟨hK,hzero⟩
  change ∑ᶠ w, D w = _
  rw [finsum_eq_sum_of_support_subset _ hfin, xiDiskCount, Nat.cast_sum]
  exact Finset.sum_congr rfl fun w hw => hin w ((mem_diskRoots _ _ _).mp hw).1

/-- Jensen bounds the complete disk count (including off-axis roots) using
one actual real Mellin moment of the pole-subtracted theta kernel. -/
theorem xi_disk_count_le_theta (R : ℝ) (hR : 0 < R) :
    (xiDiskCount R : ℝ) ≤
      Real.log (2 * (1 + (1+2*R)^2 * (completedRiemannZeta₀ (2+2*(R:ℂ))).re)) /
        Real.log 2 := by
  let a : ℝ := 2+2*R
  let Y := (completedRiemannZeta₀ a).re
  let M := 1 + (1+2*R)^2 * Y
  have hab : 1/2 < a := by dsimp [a]; linarith
  have hY : 0 ≤ Y := (norm_nonneg _).trans (norm_completedZeta₀_le_real_moment hab
    (s := (a:ℂ)) (by simp; linarith) (by simp))
  have hM : 1 ≤ M := by dsimp [M]; linarith [mul_nonneg (sq_nonneg (1+2*R)) hY]
  have hcen : centeredXi (1/2) = 1/2 := by norm_num [centeredXi]
  have h := AnalyticOnNhd.sum_divisor_le (f := centeredXi) (c := 1/2) (r := R)
    (R := 2*R) (M := M) (by simpa [abs_of_pos hR]) (by
      rw [abs_of_pos hR, abs_of_pos (by positivity : 0 < 2*R)]; linarith) hM
    (fun z _ => differentiable_centeredXi.analyticAt z) (by rw [hcen]; norm_num) ?_
  · rw [abs_of_pos hR, xi_disk_divisor, hcen] at h
    have hrat : 2*R/R = 2 := by field_simp
    rw [hrat] at h
    norm_num at h
    have hcast : (a:ℂ) = 2+2*(R:ℂ) := by dsimp [a]; push_cast; ring
    have harg : M / (1/2) = 2*(1+(1+2*R)^2*(completedRiemannZeta₀ (2+2*(R:ℂ))).re) := by
      dsimp only [M,Y]; rw [hcast]; ring
    simpa only [harg] using h
  · intro z hz
    have hnorm : ‖z-(1/2 : ℂ)‖ = 2*R := by
      simpa [Metric.mem_sphere, dist_eq_norm, abs_of_pos (by positivity : 0 < 2*R)] using hz
    let s : ℂ := 1/2 + z
    have hsub : s-1 = z-1/2 := by dsimp [s]; ring
    have hy : ‖s-1‖ = 2*R := by rw [hsub,hnorm]
    have hs : ‖s‖ ≤ 1+2*R := by
      simpa [hy, add_comm] using norm_add_le (s-1) 1
    have hre := (abs_le.mp ((Complex.abs_re_le_norm (s-1)).trans_eq hy))
    simp only [Complex.sub_re, Complex.one_re] at hre
    have hΛ : ‖completedRiemannZeta₀ s‖ ≤ Y := norm_completedZeta₀_le_real_moment hab
      (by dsimp [a]; linarith [hre.1]) (by dsimp [a]; linarith [hre.2])
    have hS : ‖s‖ * ‖s-1‖ ≤ (1+2*R)^2 := by
      rw [pow_two]
      exact mul_le_mul hs (by linarith [hy]) (norm_nonneg _) (by linarith)
    change ‖(1+s*(s-1)*completedRiemannZeta₀ s)/2‖ ≤ M
    rw [norm_div, Complex.norm_ofNat, div_le_iff₀ (by norm_num : (0:ℝ)<2)]
    have hprod := mul_le_mul hS hΛ (norm_nonneg _) (sq_nonneg _)
    have hadd := norm_add_le (1:ℂ) (s*(s-1)*completedRiemannZeta₀ s)
    simp only [norm_one, norm_mul] at hadd
    dsimp [M]
    linarith

end HilbertPolya.Weil
