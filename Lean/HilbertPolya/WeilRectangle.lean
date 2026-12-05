import HilbertPolya.RectangularCauchy
import HilbertPolya.WeilResidues

noncomputable section
open Complex Set
namespace HilbertPolya.Weil

def rectRoots (a b c d : ℝ) : Finset ℂ :=
  (finite_centeredXi_roots (isCompact_Icc.reProdIm isCompact_Icc :
    IsCompact (Icc a b ×ℂ Icc c d))).toFinset

@[simp] theorem mem_rectRoots (a b c d : ℝ) (w : ℂ) :
    w ∈ rectRoots a b c d ↔ w ∈ Icc a b ×ℂ Icc c d ∧ centeredXi w = 0 := by
  simp [rectRoots]

/-- Exact multiple-residue formula on each root-free rectangular frame.
The horizontal and vertical integrals use the same orientation as the
two sides of the global Weil identity. -/
theorem centeredXi_rect_residues (J : ℂ → ℂ) (hJ : Differentiable ℂ J)
    {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (hbd : ∀ z ∈ rectFrame a b c d, centeredXi z ≠ 0) :
    rectBoundary (fun z => J z * logDeriv centeredXi z) a b c d =
      (2 * (Real.pi : ℂ) * I) * ∑ w ∈ rectRoots a b c d,
        (analyticOrderNatAt centeredXi w : ℂ) * J w := by
  classical
  let K := Icc a b ×ℂ Icc c d
  let S := rectRoots a b c d
  let m (w : ℂ) : ℂ := analyticOrderNatAt centeredXi w
  obtain ⟨H,hH,eH⟩ := centeredXi_regularPart K S (fun z hz hzero =>
    (mem_rectRoots a b c d z).mpr ⟨hz,hzero⟩)
  have hn (z : ℂ) (hz : z ∈ rectFrame a b c d) : z ∉ S :=
    fun h => hbd z hz ((mem_rectRoots _ _ _ _ _).mp h).2
  have hinterior (w : ℂ) (hw : w ∈ S) : a < w.re ∧ w.re < b ∧ c < w.im ∧ w.im < d := by
    obtain ⟨hK,hzero⟩ := (mem_rectRoots a b c d w).mp hw
    have he : ¬ (w.re = a ∨ w.re = b ∨ w.im = c ∨ w.im = d) :=
      fun h => hbd w ⟨hK,h⟩ hzero
    have hk := Complex.mem_reProdIm.mp hK
    rcases hk with ⟨⟨h₁,h₂⟩,h₃,h₄⟩
    push_neg at he
    exact ⟨lt_of_le_of_ne h₁ he.1.symm,lt_of_le_of_ne h₂ he.2.1,
      lt_of_le_of_ne h₃ he.2.2.1.symm,lt_of_le_of_ne h₄ he.2.2.2⟩
  let F (z : ℂ) := J z * H z
  let P (w z : ℂ) := m w * J z / (z-w)
  have hF : DifferentiableOn ℂ F K := hJ.differentiableOn.mul hH.differentiableOn
  have hFr : ContinuousOn F (rectFrame a b c d) := hF.continuousOn.mono fun _ hz => hz.1
  have hP (w : ℂ) (hw : w ∈ S) : ContinuousOn (P w) (rectFrame a b c d) := by
    apply (continuous_const.mul hJ.continuous).continuousOn.div (continuous_id.sub continuous_const).continuousOn
    intro z hz
    apply sub_ne_zero.mpr
    intro e
    change z = w at e
    exact hn z hz (e.symm ▸ hw)
  have heq (z : ℂ) (hz : z ∈ rectFrame a b c d) : J z * logDeriv centeredXi z =
      F z + ∑ w ∈ S, P w z := by
    have e := eH z (hn z hz)
    change H z = logDeriv centeredXi z - ∑ w ∈ S, m w / (z-w) at e
    change _ = J z * H z + _
    rw [← eq_sub_iff_add_eq.mp e, mul_add, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro w _
    dsimp [P]
    ring
  rw [rectBoundary_split S _ F P hab hcd hFr hP heq]
  have hz : rectBoundary F a b c d = 0 := rectBoundary_zero (by simpa [uIcc_of_le hab,uIcc_of_le hcd] using hF)
  rw [hz,zero_add,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro w hw
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hinterior w hw
  exact rectBoundary_cauchy (fun z => m w * J z) ((differentiable_const _).mul hJ) w h₁ h₂ h₃ h₄

end HilbertPolya.Weil

