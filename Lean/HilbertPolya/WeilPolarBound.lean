import HilbertPolya.WeilGoodHeights

noncomputable section
open Complex Set
namespace HilbertPolya.Weil

/-- On the same upper and lower edges, the actual principal parts from an
arbitrary disk cost at most its multiplicity count times the inverse spacing. -/
theorem xi_polar_parts_on_good_heights :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ∃ t ∈ Icc (n:ℝ) (n+1),
    ∀ (R : ℝ) (z : ℂ), |z.im| = t →
      ‖∑ w ∈ diskRoots (1/2) R, (analyticOrderNatAt centeredXi w : ℂ)/(z-w)‖ ≤
        (xiDiskCount R : ℝ) * (C*((n:ℝ)+6)^2) := by
  obtain ⟨C, hC, heights⟩ := xi_good_heights
  refine ⟨C, hC, fun n => ?_⟩
  obtain ⟨t, ht, hdist⟩ := heights n
  refine ⟨t, ht, fun R z hz => ?_⟩
  let B := C*((n:ℝ)+6)^2
  have hB : 0 < B := by dsimp [B]; positivity
  have hinv (w : ℂ) (hw : centeredXi w = 0) : 1/‖z-w‖ ≤ B := by
    have hd : 1/B ≤ ‖z-w‖ := calc
      _ ≤ abs (t-|w.im|) := hdist w hw
      _ ≤ |z.im-w.im| := by rw [← hz]; exact abs_abs_sub_abs_le _ _
      _ ≤ ‖z-w‖ := Complex.abs_im_le_norm (z-w)
    have hpos := lt_of_lt_of_le (one_div_pos.mpr hB) hd
    apply (div_le_iff₀ hpos).mpr
    simpa [mul_comm] using (div_le_iff₀ hB).mp hd
  calc
    _ ≤ ∑ w ∈ diskRoots (1/2) R, ‖(analyticOrderNatAt centeredXi w : ℂ)/(z-w)‖ :=
      norm_sum_le _ _
    _ ≤ ∑ w ∈ diskRoots (1/2) R, (analyticOrderNatAt centeredXi w : ℝ)*B := by
      apply Finset.sum_le_sum
      intro w hw
      rw [norm_div, Complex.norm_natCast, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left (by simpa using hinv w ((mem_diskRoots _ _ _).mp hw).2)
        (Nat.cast_nonneg _)
    _ = _ := by simp [xiDiskCount, Finset.sum_mul, B]

end HilbertPolya.Weil
