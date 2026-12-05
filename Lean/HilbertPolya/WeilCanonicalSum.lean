import HilbertPolya.WeilBlaschke
import HilbertPolya.WeilZeroCount

noncomputable section
open Complex Metric
namespace HilbertPolya.Weil

/-- The full finite correction in the disk factorization is counted with
the analytic multiplicities of the original, unshifted centered xi. -/
theorem xi_canonical_sum_bound {R B : ℝ} {z : ℂ} (hR : 0 < R) (hB : 0 < B)
    (hz : ‖z-(1/2:ℂ)‖ ≤ R/2)
    (hsep : ∀ w ∈ diskRoots (1/2) R, 1/B ≤ ‖z-w‖) :
    ‖∑ w ∈ diskRoots (1/2) R, (analyticOrderNatAt centeredXi w : ℂ) *
      logDeriv (Complex.canonicalFactor R (w-1/2)) (z-1/2)‖ ≤
      (xiDiskCount R : ℝ) * (2/R+B) := by
  classical
  calc
    _ ≤ ∑ w ∈ diskRoots (1/2) R, ‖(analyticOrderNatAt centeredXi w : ℂ) *
      logDeriv (Complex.canonicalFactor R (w-1/2)) (z-1/2)‖ := norm_sum_le _ _
    _ ≤ ∑ w ∈ diskRoots (1/2) R, (analyticOrderNatAt centeredXi w : ℝ)*(2/R+B) := by
      apply Finset.sum_le_sum
      intro w hw
      have hn : ‖w-(1/2:ℂ)‖ ≤ R := by
        simpa only [mem_closedBall,dist_eq_norm] using ((mem_diskRoots _ _ _).mp hw).1
      have hD : 0 < ‖z-w‖ := lt_of_lt_of_le (one_div_pos.mpr hB) (hsep w hw)
      have hne : z-1/2 ≠ w-1/2 := by
        intro he
        exact (sub_ne_zero.mp (norm_pos_iff.mp hD)) (sub_left_inj.mp he)
      have h := canonicalFactor_polar_error hR hn hz hne
      rw [show (z-1/2)-(w-1/2) = z-w by ring] at h
      have hd : 1/‖z-w‖ ≤ B := (div_le_iff₀ hD).mpr (by
        simpa [mul_comm] using (div_le_iff₀ hB).mp (hsep w hw))
      let L := logDeriv (Complex.canonicalFactor R (w-1/2)) (z-1/2)
      have hsum : ‖L‖ ≤ ‖L+1/(z-w)‖ + ‖1/(z-w)‖ := by
        simpa only [add_sub_cancel_right] using norm_sub_le (L+1/(z-w)) (1/(z-w))
      rw [norm_div, norm_one] at hsum
      rw [norm_mul, Complex.norm_natCast]
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      exact hsum.trans (add_le_add h hd)
    _ = _ := by simp [xiDiskCount, Finset.sum_mul]

end HilbertPolya.Weil
