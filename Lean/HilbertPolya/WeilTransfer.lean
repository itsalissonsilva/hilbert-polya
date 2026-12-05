import HilbertPolya.Transfer
import HilbertPolya.Weil
import Mathlib.NumberTheory.LSeries.RiemannZeta

noncomputable section
open Filter Complex MeasureTheory

namespace HilbertPolya.Weil

/-- Entire centered xi, including the removable values at both ends of the strip. -/
def centeredXi (z : ℂ) : ℂ :=
  let s := 1 / 2 + z
  (1 + s * (s - 1) * completedRiemannZeta₀ s) / 2

theorem differentiable_centeredXi : Differentiable ℂ centeredXi := by
  unfold centeredXi
  have := differentiable_completedZeta₀
  fun_prop

theorem centeredXi_neg (z : ℂ) : centeredXi (-z) = centeredXi z := by
  unfold centeredXi
  dsimp only
  rw [show 1 / 2 + -z = 1 - (1 / 2 + z) by ring, completedRiemannZeta₀_one_sub]
  ring

theorem order_at_root {w : ℂ} (hw : centeredXi w = 0) :
    ∃ m : ℕ, analyticOrderAt centeredXi w = (m : ℕ∞) + 1 := by
  have ha := differentiable_centeredXi.analyticAt
  have hfin : analyticOrderAt centeredXi w ≠ ⊤ := by
    intro h
    have hid := (AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero w ha).mp h
    have := congrFun hid (1 / 2)
    norm_num [centeredXi] at this
  have hcast := Nat.cast_analyticOrderNatAt hfin
  cases hn : analyticOrderNatAt centeredXi w with
  | zero =>
    rw [hn, Nat.cast_zero] at hcast
    exact False.elim (((ha w).analyticOrderAt_ne_zero.mpr hw) hcast.symm)
  | succ m => exact ⟨m, by simpa [hn] using hcast.symm⟩

def laplace (f : Signal) (z : ℂ) : ℂ := ∫ u : ℝ, f u * exp (-z * u)

/-- Transform of the even part of the autocorrelation, with evenization after
the entire complex test has been assembled. -/
def multiplier (f : Signal) (z : ℂ) : ℂ :=
  (laplace f z * star (laplace f (-star z)) +
    laplace f (-z) * star (laplace f (star z))) / 2

theorem multiplier_neg (f : Signal) (z : ℂ) : multiplier f (-z) = multiplier f z := by
  simp [multiplier, add_comm]

theorem multiplier_re_nonneg_on_axis (f : Signal) {z : ℂ} (hz : z.re = 0) :
    0 ≤ (multiplier f z).re := by
  have hstar : star z = -z := by
    apply Complex.ext <;> simp [hz]
  simp only [multiplier, hstar, neg_neg, Complex.div_ofNat_re, Complex.add_re,
    Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
  nlinarith [sq_nonneg (laplace f z).re, sq_nonneg (laplace f z).im,
    sq_nonneg (laplace f (-z)).re, sq_nonneg (laplace f (-z)).im]

/-- The local version of (7)-(8). In particular the sequence can depend on
the point and the test. The residual holomorphic term is allowed to vary. -/
def WindowTransfer : Prop := ∀ (f : tests) (w : ℂ), 0 < w.re →
  AnalyticAt ℂ (multiplier f.val) w ∧
    ∃ (U : Set ℂ) (F : ℕ → ℂ → ℂ) (E₀ : ℂ → ℂ),
      IsOpen U ∧ w ∈ U ∧ (∀ n, Differentiable ℂ (F n)) ∧ AnalyticAt ℂ E₀ w ∧
      TendstoLocallyUniformlyOn (fun n => centeredXi * F n)
        (multiplier f.val * deriv centeredXi + centeredXi * E₀) atTop U

theorem multiplier_zero_off_axis (h : WindowTransfer) (f : tests) {z : ℂ}
    (hz : centeredXi z = 0) (hoff : z.re ≠ 0) : multiplier f.val z = 0 := by
  have right (w : ℂ) (hw : 0 < w.re) (hzero : centeredXi w = 0) :
      multiplier f.val w = 0 := by
    obtain ⟨m, hm⟩ := order_at_root hzero
    obtain ⟨hJ, U, F, E₀, hU, hmem, hF, hE₀, hlim⟩ := h f w hw
    exact transfer_forces_test_zero hU hmem differentiable_centeredXi hF hJ hE₀ hlim m hm
  rcases lt_or_gt_of_ne hoff with hneg | hpos
  · rw [← multiplier_neg f.val z]
    exact right (-z) (by simpa) (by simpa [centeredXi_neg] using hz)
  · exact right z hpos hz

/-- The explicit formula with every root present, including possible roots
away from the axis. This is a separate analytic input to the transfer. -/
def MixedExplicitFormula : Prop := ∀ f : tests,
  HasSum (fun w : {w : ℂ // centeredXi w = 0} =>
    (analyticOrderNatAt centeredXi w : ℝ) * (multiplier f.val w).re)
    (form f.val f.val).re

/-- Arbitrary mixed coefficients are included because the test space is a
complex submodule and the theorem applies to each of its elements. -/
theorem positive_of_windowTransfer (h : WindowTransfer) (hef : MixedExplicitFormula) :
    Positive := by
  intro f
  rw [← (hef f).tsum_eq]
  apply tsum_nonneg
  intro w
  apply mul_nonneg (Nat.cast_nonneg _)
  by_cases hw : w.val.re = 0
  · exact multiplier_re_nonneg_on_axis _ hw
  · rw [multiplier_zero_off_axis h f w.property hw]
    simp

end HilbertPolya.Weil
