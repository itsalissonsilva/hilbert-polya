import HilbertPolya.ThetaMoment
import HilbertPolya.ThetaPrimitive
import Mathlib.Analysis.Calculus.SmoothSeries

noncomputable section
open Set
namespace HilbertPolya.Weil
namespace ThetaDifferential

private def y (n : ℕ) (t : ℝ) := Real.pi*((n:ℝ)+1)^2*Real.exp (2*t)
private def p (n : ℕ) (t : ℝ) := Real.exp (t/2)*Real.exp (-y n t)
private def v (n : ℕ) (t : ℝ) := p n t * (1/2-2*y n t)
private def q (n : ℕ) (t : ℝ) := Real.exp (t/2)*(4*(y n t)^2-6*y n t)*Real.exp (-y n t)
private def b (n : ℕ) := 128*Real.exp 1*Real.exp (-(n:ℝ))

private theorem three_le_y (n : ℕ) {t : ℝ} (ht : 0 ≤ t) : 3 ≤ y n t := by
  have hbase : 3 ≤ Real.pi*((n:ℝ)+1)^2 := by
    nlinarith [mul_le_mul_of_nonneg_right Real.pi_gt_three.le (sq_nonneg ((n:ℝ)+1)),
      Nat.cast_nonneg (α := ℝ) n, sq_nonneg (n:ℝ)]
  exact hbase.trans (le_mul_of_one_le_right (by linarith) (Real.one_le_exp (by linarith)))

private theorem y_deriv (n : ℕ) (t : ℝ) : HasDerivAt (y n) (2*y n t) t := by
  have h := (((hasDerivAt_id t).const_mul 2).exp).const_mul (Real.pi*((n:ℝ)+1)^2)
  convert h using 1 <;> first | rfl | (funext x; rfl) | (simp only [y, id_eq]; ring)

private theorem p_deriv (n : ℕ) (t : ℝ) : HasDerivAt (p n) (v n t) t := by
  have h := (((hasDerivAt_id t).div_const 2).exp).mul ((y_deriv n t).neg.exp)
  convert h using 1 <;> first | rfl | (funext x; rfl) | (simp only [v, p, id_eq, Pi.neg_apply]; ring)

private theorem v_deriv (n : ℕ) (t : ℝ) : HasDerivAt (v n) (q n t + p n t/4) t := by
  have h := (p_deriv n t).mul ((hasDerivAt_const t (1/2:ℝ)).sub ((y_deriv n t).const_mul 2))
  convert h using 1 <;> first | rfl | (funext x; rfl) | (simp only [v, q, p, Pi.sub_apply]; ring)

private theorem bounds (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    ‖v n t‖ ≤ b n ∧ ‖q n t + p n t/4‖ ≤ b n := by
  have hy := three_le_y n ht
  have hm := CutoffEstimate.thetaSummand_bound n ht
  change 0 ≤ q n t ∧ q n t ≤ _ at hm
  have hp : 0 ≤ p n t := mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
  have hpol : 2*y n t + 1 ≤ 4*(y n t)^2-6*y n t := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hy) (by linarith : 0 ≤ y n t)]
  have hq : q n t = p n t * (4*(y n t)^2-6*y n t) := by unfold q p; ring
  have hv : v n t ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hp (by linarith)
  have small := mul_le_mul_of_nonneg_left hpol hp
  have hb : 2*q n t ≤ b n := by
    have hh : Real.exp (t/2-t^2) ≤ Real.exp 1 := Real.exp_le_exp.mpr
      (by nlinarith [sq_nonneg (t-1/4)])
    unfold b
    nlinarith only [mul_le_mul_of_nonneg_right hh (Real.exp_pos (-(n:ℝ))).le, hm.2]
  rw [Real.norm_eq_abs, abs_of_nonpos hv, Real.norm_eq_abs,
    abs_of_nonneg (add_nonneg hm.1 (div_nonneg hp (by norm_num)))]
  rw [hq] at hb ⊢
  unfold v
  constructor <;> nlinarith only [hb, small, hp, mul_nonneg hp (by linarith : 0 ≤ y n t)]

private theorem p_hasSum (t : ℝ) : HasSum (fun n => p n t) (thetaPrimitive t) := by
  simpa [p, y, neg_mul] using thetaPrimitive_hasSum t

private theorem b_summable : Summable b := Real.summable_exp_neg_nat.mul_left _

private theorem v_summable {t : ℝ} (ht : 0 ≤ t) : Summable (fun n => v n t) :=
  b_summable.of_norm_bounded fun n => (bounds n ht).1

private theorem deriv_eq {t : ℝ} (ht : 0 < t) :
    deriv thetaPrimitive t = ∑' n, v n t := by
  have h := hasDerivAt_tsum_of_isPreconnected b_summable isOpen_Ioi isPreconnected_Ioi
    (fun n u _ => p_deriv n u) (fun n u (hu : 0 < u) => (bounds n hu.le).1)
    (show (1:ℝ) ∈ Ioi 0 by norm_num) (p_hasSum 1).summable ht
  simpa only [(p_hasSum _).tsum_eq] using h.deriv

end ThetaDifferential
open ThetaDifferential in
theorem thetaPrimitive_bounds {t : ℝ} (ht : 0 < t) :
    |thetaPrimitive t| ≤ CutoffEstimate.theta t ∧
    |deriv thetaPrimitive t| ≤ CutoffEstimate.theta t := by
  have hq : Summable (fun n => q n t) := by
    have ha := b_summable.of_norm_bounded (fun n => (bounds n ht.le).2)
    simpa using ha.sub ((p_hasSum t).summable.div_const 4)
  have hqt : (∑' n, q n t) = CutoffEstimate.theta t := by
    simp only [CutoffEstimate.theta, abs_of_pos ht, q, y]
  rw [← hqt, ← (p_hasSum t).tsum_eq, deriv_eq ht]
  have he (n : ℕ) : ‖p n t‖ ≤ q n t ∧ ‖v n t‖ ≤ q n t := by
    have hy := three_le_y n ht.le
    have hp : 0 ≤ p n t := mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
    have hv : v n t ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hp (by linarith)
    have eqn : q n t = p n t * (4*(y n t)^2-6*y n t) := by unfold q p; ring
    rw [Real.norm_eq_abs, abs_of_nonneg hp, Real.norm_eq_abs, abs_of_nonpos hv, eqn]
    have hpol : 2*y n t + 1 ≤ 4*(y n t)^2-6*y n t := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hy) (by linarith : 0 ≤ y n t)]
    unfold v
    constructor <;> nlinarith only [mul_le_mul_of_nonneg_left hpol hp, hp,
      mul_nonneg hp (by linarith : 0 ≤ y n t)]
  have hp := (p_hasSum t).summable.norm
  have hv := (v_summable ht.le).norm
  exact ⟨(norm_tsum_le_tsum_norm hp).trans (hp.tsum_le_tsum (fun n => (he n).1) hq),
    (norm_tsum_le_tsum_norm hv).trans (hv.tsum_le_tsum (fun n => (he n).2) hq)⟩

open ThetaDifferential in
/-- The arithmetic kernel is the deflated second derivative of the original
Jacobi primitive on the open half-line. -/
theorem thetaPrimitive_second {t : ℝ} (ht : 0 < t) :
    HasDerivAt (deriv thetaPrimitive)
      (CutoffEstimate.theta t + thetaPrimitive t / 4) t := by
  have h := hasDerivAt_tsum_of_isPreconnected b_summable isOpen_Ioi isPreconnected_Ioi
    (fun n u _ => v_deriv n u) (fun n u (hu : 0 < u) => (bounds n hu.le).2)
    (show (1:ℝ) ∈ Ioi 0 by norm_num) (v_summable (t:=1) (by norm_num)) ht
  have hq : Summable (fun n => q n t) := by
    have hadd := b_summable.of_norm_bounded (fun n => (bounds n ht.le).2)
    simpa using hadd.sub ((p_hasSum t).summable.div_const 4)
  have hsum : (∑' n, q n t) = CutoffEstimate.theta t := by
    simp only [CutoffEstimate.theta, abs_of_pos ht, q, y]
  rw [hq.tsum_add ((p_hasSum t).summable.div_const 4), hsum, tsum_div_const,
    (p_hasSum t).tsum_eq] at h
  exact h.congr_of_eventuallyEq ((isOpen_Ioi.eventually_mem ht).mono fun _ hu => deriv_eq hu)

end HilbertPolya.Weil
