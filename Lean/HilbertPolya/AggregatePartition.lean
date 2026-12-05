import HilbertPolya.WeilRectangle

noncomputable section
open Complex Set

namespace HilbertPolya.Weil

/-- At an admissible height, shrink the central strip while avoiding the finitely
many real coordinates of roots on its new edges. Only the two *sums* on the
outer rectangles are assumed to vanish. -/
theorem exists_small_central_total (f : tests) {T : ℝ} (hT : 0 < T)
    (hbd : ∀ z ∈ rectFrame (-1) 1 (-T) T, centeredXi z ≠ 0)
    (houter : ∀ {a b : ℝ}, a ≤ b → (0 < a ∨ b < 0) →
      (∀ z ∈ rectFrame a b (-T) T, centeredXi z ≠ 0) →
      (∑ w ∈ rectRoots a b (-T) T,
        (analyticOrderNatAt centeredXi w : ℂ) * multiplier f.val w) = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ d : ℝ, 0 < d ∧ d < ε ∧ d < 1 ∧
      (∑ w ∈ rectRoots (-1) 1 (-T) T,
        (analyticOrderNatAt centeredXi w : ℂ) * multiplier f.val w) =
      ∑ w ∈ rectRoots (-d) d (-T) T,
        (analyticOrderNatAt centeredXi w : ℂ) * multiplier f.val w := by
  classical
  let full := rectRoots (-1) 1 (-T) T
  obtain ⟨d, hd, hav⟩ := (Set.Ioo_infinite (lt_min hε zero_lt_one)).exists_notMem_finset
    (full.image (fun w : ℂ => |w.re|))
  obtain ⟨hdε, hd₁⟩ := lt_min_iff.mp hd.2
  have hpos := hd.1
  have hcut (w : ℂ) (hw : w ∈ full) : w.re ≠ -d ∧ w.re ≠ d := by
    have hne : |w.re| ≠ d := fun he => hav (Finset.mem_image.mpr ⟨w, hw, he⟩)
    constructor
    · intro he
      exact hne (by rw [he, abs_neg, abs_of_pos hpos])
    · intro he
      exact hne (by rw [he, abs_of_pos hpos])
  have frame {a b : ℝ} (ha : a = -1 ∨ a = d) (hb : b = 1 ∨ b = -d) :
      ∀ z ∈ rectFrame a b (-T) T, centeredXi z ≠ 0 := by
    intro z hz hz₀
    obtain ⟨⟨hxa,hxb⟩, hy⟩ := Complex.mem_reProdIm.mp hz.1
    have hx : z.re ∈ Icc (-1 : ℝ) 1 := by
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> constructor <;> linarith
    have hK := Complex.mem_reProdIm.mpr (And.intro hx hy)
    have hc := hcut z ((mem_rectRoots _ _ _ _ _).mpr ⟨hK,hz₀⟩)
    apply hbd z _ hz₀
    refine ⟨hK, ?_⟩
    rcases hz.2 with h | h | h | h
    · rcases ha with rfl | rfl
      · exact Or.inl h
      · exact (hc.2 h).elim
    · rcases hb with rfl | rfl
      · exact Or.inr (Or.inl h)
      · exact (hc.1 h).elim
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
  let left := rectRoots (-1) (-d) (-T) T
  let mid := rectRoots (-d) d (-T) T
  let right := rectRoots d 1 (-T) T
  have split : full = (left ∪ mid) ∪ right := by
    ext w
    simp only [full, left, mid, right, Finset.mem_union, mem_rectRoots, Complex.mem_reProdIm,
      Set.mem_Icc]
    grind
  have cut_ne (w : ℂ) (hw : w ∈ mid) : w.re ≠ -d ∧ w.re ≠ d := by
    apply hcut
    rw [split]
    exact Finset.mem_union_left _ (Finset.mem_union_right _ hw)
  have disj₁ : Disjoint left mid := by
    apply Finset.disjoint_left.mpr
    intro w hl hm
    exact (cut_ne w hm).1 (le_antisymm
      (Complex.mem_reProdIm.mp ((mem_rectRoots _ _ _ _ _).mp hl).1).1.2
      (Complex.mem_reProdIm.mp ((mem_rectRoots _ _ _ _ _).mp hm).1).1.1)
  have disj₂ : Disjoint (left ∪ mid) right := by
    apply Finset.disjoint_left.mpr
    intro w hlu hr
    have hlo := (Complex.mem_reProdIm.mp ((mem_rectRoots _ _ _ _ _).mp hr).1).1.1
    rcases Finset.mem_union.mp hlu with hl | hm
    · have hhi := (Complex.mem_reProdIm.mp ((mem_rectRoots _ _ _ _ _).mp hl).1).1.2
      linarith
    · exact (cut_ne w hm).2 (le_antisymm
        (Complex.mem_reProdIm.mp ((mem_rectRoots _ _ _ _ _).mp hm).1).1.2 hlo)
  have hl := houter (a := -1) (b := -d) (by linarith) (Or.inr (by linarith))
    (frame (Or.inl rfl) (Or.inr rfl))
  have hr := houter (a := d) (b := 1) hd₁.le (Or.inl hpos)
    (frame (Or.inr rfl) (Or.inl rfl))
  refine ⟨d, hpos, hdε, hd₁, ?_⟩
  change (∑ w ∈ full, _) = ∑ w ∈ mid, _
  rw [split, Finset.sum_union disj₂, Finset.sum_union disj₁]
  simpa only [left, right, hl, hr, zero_add, add_zero]

end HilbertPolya.Weil
