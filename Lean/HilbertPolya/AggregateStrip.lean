import HilbertPolya.MultiplierQuadratic
import HilbertPolya.WeilRectangle

noncomputable section
open Complex
namespace HilbertPolya.Weil

/-- The central strip costs at most the sum of the root multiplicities times
the quadratic test error. All roots in the rectangle are counted. -/
theorem central_total_lower (f : tests) (T : ℝ) {K : ℝ} (hK : 0 ≤ K)
    (hJ : ∀ z : ℂ, |z.re| ≤ 1 → -(K * z.re ^ 2) ≤ (multiplier f.val z).re)
    {d : ℝ} (hd : 0 ≤ d) (hd1 : d ≤ 1) :
    -(K * (∑ w ∈ rectRoots (-1) 1 (-T) T, (analyticOrderNatAt centeredXi w : ℝ)) * d^2)
      ≤ (∑ w ∈ rectRoots (-d) d (-T) T,
        (analyticOrderNatAt centeredXi w : ℂ) * multiplier f.val w).re := by
  classical
  let S := rectRoots (-d) d (-T) T
  let R := rectRoots (-1) 1 (-T) T
  let m (w : ℂ) : ℝ := analyticOrderNatAt centeredXi w
  have range (w : ℂ) (hw : w ∈ S) : |w.re| ≤ d :=
    abs_le.mpr (((mem_rectRoots _ _ _ _ _).mp hw).1.1)
  have sub : S ⊆ R := by
    intro w hw
    obtain ⟨⟨hreal,him⟩,hzero⟩ := (mem_rectRoots _ _ _ _ _).mp hw
    exact (mem_rectRoots _ _ _ _ _).mpr
      ⟨⟨⟨by linarith [hreal.1],by linarith [hreal.2]⟩,him⟩,hzero⟩
  have hm (w : ℂ) : 0 ≤ m w := Nat.cast_nonneg _
  have hcount : (∑ w ∈ S, m w) ≤ ∑ w ∈ R, m w :=
    Finset.sum_le_sum_of_subset_of_nonneg sub (fun w _ _ => hm w)
  have herror (w : ℂ) (hw : w ∈ S) : -(K*d^2) ≤ (multiplier f.val w).re := by
    have hr := range w hw
    have hsq : w.re^2 ≤ d^2 := by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hr 2
    exact (neg_le_neg (mul_le_mul_of_nonneg_left hsq hK)).trans (hJ w (hr.trans hd1))
  have hsum := Finset.sum_le_sum (s := S) (fun w hw => mul_le_mul_of_nonneg_left (herror w hw) (hm w))
  rw [← Finset.sum_mul] at hsum
  have hcoeff := mul_le_mul_of_nonneg_right hcount (mul_nonneg hK (sq_nonneg d))
  have H : -(K * (∑ w ∈ R, m w) * d^2) ≤ ∑ w ∈ S, m w * (multiplier f.val w).re := by
    linarith only [hsum, hcoeff]
  simpa only [Complex.re_sum, Complex.mul_re, Complex.natCast_re, Complex.natCast_im,
    zero_mul, sub_zero, R, S, m] using H

/-- The full total at this height is independent of the central width.
Choosing the width after fixing the total and the finite count forces its sign. -/
theorem aggregate_strip_nonneg (f : tests) (T : ℝ)
    (hcentral : ∀ ε : ℝ, 0 < ε → ∃ d : ℝ, 0 < d ∧ d < ε ∧ d < 1 ∧
      (∑ w ∈ rectRoots (-1) 1 (-T) T, (analyticOrderNatAt centeredXi w : ℂ) * multiplier f.val w)
      = ∑ w ∈ rectRoots (-d) d (-T) T, (analyticOrderNatAt centeredXi w : ℂ) * multiplier f.val w) :
    0 ≤ (∑ w ∈ rectRoots (-1) 1 (-T) T,
      (analyticOrderNatAt centeredXi w : ℂ) * multiplier f.val w).re := by
  classical
  obtain ⟨K,hK,hJ⟩ := multiplier_quadratic_lower f
  let N := ∑ w ∈ rectRoots (-1) 1 (-T) T, (analyticOrderNatAt centeredXi w : ℝ)
  let I := (∑ w ∈ rectRoots (-1) 1 (-T) T,
    (analyticOrderNatAt centeredXi w : ℂ) * multiplier f.val w).re
  change 0 ≤ I
  by_contra! hI
  have hKN : 0 ≤ K*N := mul_nonneg hK (Finset.sum_nonneg (fun w _ => Nat.cast_nonneg _))
  have hp : 0 < K*N+1 := by linarith
  obtain ⟨d,hd,hsmall,hd1,he⟩ := hcentral (-I/(K*N+1)) (div_pos (neg_pos.mpr hI) hp)
  have hbound : -(K*N*d^2) ≤ I := by
    dsimp only [I]
    rw [he]
    exact central_total_lower f T hK hJ hd.le hd1.le
  have hsq : d^2 ≤ d := by nlinarith [mul_nonneg hd.le (sub_nonneg.mpr hd1.le)]
  have hbudget := (lt_div_iff₀ hp).mp hsmall
  nlinarith only [hbound, hbudget, hd, mul_le_mul_of_nonneg_left hsq hKN]

end HilbertPolya.Weil
