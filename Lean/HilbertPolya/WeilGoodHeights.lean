import HilbertPolya.WeilAbsoluteConvergence
import Mathlib.Data.Fintype.Pigeonhole

noncomputable section
open Complex Metric Set
namespace HilbertPolya.Weil

/-- A grid in a unit interval with one more point than the finite set of
forbidden values. Each open forbidden interval meets at most one point. -/
theorem height_avoiding_finset {α : Type*} (s : Finset α) (v : α → ℝ) (A : ℝ) :
    ∃ t ∈ Icc A (A+1), ∀ w ∈ s, 1/(2*((s.card:ℝ)+1)) ≤ |t-v w| := by
  classical
  let m : ℝ := (s.card:ℝ)+1
  have hm : 0 < m := by dsimp [m]; positivity
  have good : ∃ i : Fin (s.card+1), ∀ w ∈ s,
      1/2 ≤ |(i.val:ℝ)-m*(v w-A)| := by
    by_contra! bad
    choose g hg hgdist using bad
    let b (i : Fin (s.card+1)) : s := ⟨g i, hg i⟩
    obtain ⟨i, j, hij, he⟩ := Fintype.exists_ne_map_eq_of_card_lt b (by simp)
    have he' : g i = g j := congrArg Subtype.val he
    have hi := abs_lt.mp (hgdist i)
    have hj := abs_lt.mp (hgdist j)
    rw [he'] at hi
    rcases lt_trichotomy i.val j.val with h | h | h
    · have h' : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast h
      linarith
    · exact hij (Fin.ext h)
    · have h' : (j.val:ℝ)+1 ≤ i.val := by exact_mod_cast h
      linarith
  obtain ⟨i, hi⟩ := good
  refine ⟨A+i.val/m, ⟨by linarith [div_nonneg (Nat.cast_nonneg (α := ℝ) i.val) hm.le], ?_⟩, ?_⟩
  · have hle : (i.val:ℝ) ≤ m := by dsimp [m]; exact_mod_cast i.isLt.le
    linarith [(div_le_one hm).mpr hle]
  · intro w hw
    calc
      _ = (1/2)/m := by change 1/(2*m) = _; ring
      _ ≤ |(i.val:ℝ)-m*(v w-A)|/m := div_le_div_of_nonneg_right (hi w hw) hm.le
      _ = |((i.val:ℝ)-m*(v w-A))/m| := by rw [abs_div, abs_of_pos hm]
      _ = |A+i.val/m-v w| := by
        congr 1
        field_simp
        <;> ring

private theorem disk_card_le_count (R : ℝ) :
    (diskRoots (1/2) R).card ≤ xiDiskCount R := by
  classical
  unfold xiDiskCount
  calc
    _ = ∑ _w ∈ diskRoots (1/2) R, 1 := by simp
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro w hw
      obtain ⟨n, hn⟩ := order_at_root ((mem_diskRoots _ _ _).mp hw).2
      have he : analyticOrderAt centeredXi w = ((n+1 : ℕ) : ℕ∞) := by
        simpa only [Nat.cast_add, Nat.cast_one] using hn
      rw [analyticOrderNatAt, he]
      exact Nat.succ_le_succ (Nat.zero_le n)

/-- There is an exhaustion by symmetric horizontal edges whose distance
from every zero ordinate has an inverse-quadratic lower bound. -/
theorem xi_good_heights : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ∃ t ∈ Icc (n:ℝ) (n+1),
    ∀ w : ℂ, centeredXi w = 0 → 1/(C*((n:ℝ)+6)^2) ≤ abs (t - |w.im|) := by
  obtain ⟨B, hB, hcount⟩ := xi_disk_count_quadratic
  refine ⟨2*(B+1), by positivity, fun n => ?_⟩
  let R : ℝ := (n:ℝ)+5
  let s := diskRoots (1/2) R
  obtain ⟨t, ht, hsep⟩ := height_avoiding_finset s (fun w : ℂ => |w.im|) n
  have hn := Nat.cast_nonneg (α := ℝ) n
  have hct : (s.card:ℝ) ≤ B*((n:ℝ)+6)^2 := by
    have h := hcount (n+5) (by omega)
    push_cast at h
    have hd : (s.card:ℝ) ≤ xiDiskCount R := by exact_mod_cast disk_card_le_count R
    exact hd.trans (by convert h using 1 <;> ring)
  have hD : 1 ≤ ((n:ℝ)+6)^2 := by nlinarith [sq_nonneg (n:ℝ)]
  have hlow : 1/(2*(B+1)*((n:ℝ)+6)^2) ≤ 1/(2*((s.card:ℝ)+1)) := by
    apply one_div_le_one_div_of_le (by positivity)
    nlinarith
  refine ⟨t, ht, fun w hw => hlow.trans ?_⟩
  by_cases hmem : w ∈ s
  · exact hsep _ hmem
  · have him : (n:ℝ)+2 < |w.im| := by
      by_contra! h
      apply hmem
      refine (mem_diskRoots _ _ _).mpr ⟨?_, hw⟩
      rw [mem_closedBall, dist_eq_norm]
      have hr := abs_le.mp (centeredXi_root_in_strip hw)
      have hb := Complex.norm_le_abs_re_add_abs_im (w-(1/2:ℂ))
      have hr' : |w.re-1/2| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
      norm_num at hb
      dsimp [R]
      linarith
    have hd : 1/(2*((s.card:ℝ)+1)) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) s.card])
    exact hd.trans (by linarith [neg_le_abs (t-|w.im|), ht.2])

end HilbertPolya.Weil
