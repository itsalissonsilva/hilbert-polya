import HilbertPolya.Samples
import HilbertPolya.ZetaXi

/-! The mixed explicit formula gives the weighted Fourier norm after the
arithmetic transfer. The argument retains both signs of every ordinate. -/

noncomputable section
open Filter MeasureTheory Complex

namespace HilbertPolya.Weil

theorem multiplier_re_at_axisPoint (f : Signal) (t : ℝ) :
    (multiplier f (axisPoint t)).re =
      (‖fourier f t‖ ^ 2 + ‖fourier f (-t)‖ ^ 2) / 2 := by
  have hL (r : ℝ) : laplace f (axisPoint r) = fourier f r := by
    apply integral_congr_ae
    filter_upwards with u
    unfold axisPoint
    congr 2
    ring
  have hs : star (axisPoint t) = -axisPoint t := by
    simp [axisPoint, mul_comm]
  simp only [multiplier, hs, neg_neg, ← axisPoint_neg, hL, Complex.star_def,
    Complex.mul_conj', Complex.div_ofNat_re, Complex.add_re, ← Complex.ofReal_pow,
    Complex.ofReal_re]

/-- Summability of a nonnegative reflected average implies summability of
each summand. Reindexing then recovers the original sum. -/
private theorem hasSum_of_reflected_average {ι : Type*} (e : ι ≃ ι)
    (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i) {v : ℝ}
    (havg : HasSum (fun i => (p i + p (e i)) / 2) v) : HasSum p v := by
  have hpSum : Summable p := Summable.of_nonneg_of_le hp (fun i => by
    change p i ≤ 2 * ((p i + p (e i)) / 2)
    linarith [hp (e i)]) (havg.mul_left 2).summable
  have href : HasSum (p ∘ e) (∑' i, p i) := e.hasSum_iff.mpr hpSum.hasSum
  have hid := havg.unique ((hpSum.hasSum.add href).div_const (2 : ℝ))
  have hv : (∑' i, p i) = v := by linarith
  exact hv ▸ hpSum.hasSum

/-- The exact Parseval sum for every finite mixed test, with multiplicities
given by complex orders of vanishing of zeta. -/
theorem fourierParseval_of_windowTransfer (hwin : WindowTransfer)
    (hef : MixedExplicitFormula) : FourierParseval := by
  intro f
  let b (w : {w : ℂ // centeredXi w = 0}) : ℝ :=
    (analyticOrderNatAt centeredXi w : ℝ) * (multiplier f.val w).re
  have hroot : HasSum b (form f.val f.val).re := hef f
  have hz : ∀ w ∉ Set.range axisRootIndex, b w = 0 := by
    intro w hw
    have hvan := multiplier_zero_off_axis hwin f w.property (offAxis_of_notMem_range hw)
    simp [b, hvan]
  have hline := (axisRootIndex_injective.hasSum_iff hz).mpr hroot
  apply hasSum_of_reflected_average negOrdinate (fun i => ‖sample f i‖ ^ 2)
    (fun i => sq_nonneg _)
  refine hline.congr_fun (fun i => ?_)
  change (‖sample f i‖ ^ 2 + ‖sample f (negOrdinate i)‖ ^ 2) / 2 =
    (analyticOrderNatAt centeredXi (axisPoint i) : ℝ) * (multiplier f.val (axisPoint i)).re
  rw [sample_norm_sq, sample_norm_sq, zeroMultiplicity_negOrdinate,
    centeredXi_axis_multiplicity, multiplier_re_at_axisPoint]
  change (_ * ‖fourier f.val i.val‖ ^ 2 + _ * ‖fourier f.val (-i.val)‖ ^ 2) / 2 = _
  ring

end HilbertPolya.Weil
