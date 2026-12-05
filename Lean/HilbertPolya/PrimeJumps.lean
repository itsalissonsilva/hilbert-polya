import HilbertPolya.PrimeWindow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! The signed derivative jumps of the actual prime ramps in Log 55. -/
noncomputable section
open MeasureTheory
open scoped ContDiff

namespace HilbertPolya.Weil.PrimeJumps

def testOperator (C : ℝ → ℝ) (t : ℝ) : ℝ := deriv (deriv C) t - C t / 4

private theorem wronskian {P V G C : ℝ → ℝ} (hC : ContDiff ℝ ∞ C)
    (hP : ∀ t, HasDerivAt P (V t) t) (hV : ∀ t, HasDerivAt V (P t / 4 + G t) t)
    (hG : Continuous G) (a b : ℝ) :
    (∫ t in a..b, (P t * testOperator C t - G t * C t)) =
      (P b * deriv C b - V b * C b) - (P a * deriv C a - V a * C a) := by
  have hC' := (contDiff_infty_iff_deriv.mp hC).2
  have hC'' := (contDiff_infty_iff_deriv.mp hC').2
  have hPc : Continuous P := continuous_iff_continuousAt.mpr fun t => (hP t).continuousAt
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t => P t * deriv C t - V t * C t)
  · intro t _
    have hc := (contDiff_infty_iff_deriv.mp hC).1 t
    have hd := (contDiff_infty_iff_deriv.mp hC').1 t
    convert ((hP t).mul hd.hasDerivAt).sub ((hV t).mul hc.hasDerivAt) using 1
    unfold testOperator
    ring
  · exact ((hPc.mul (hC''.continuous.sub (hC.continuous.div_const 4))).sub
      (hG.mul hC.continuous)).intervalIntegrable _ _

private def atom (n : ℕ) (t : ℝ) := Real.exp (t/2) / n - Real.exp (-t/2)
private def speed (n : ℕ) (t : ℝ) := (Real.exp (t/2) / n + Real.exp (-t/2)) / 2

private theorem expHalf (t : ℝ) :
    HasDerivAt (fun u : ℝ => Real.exp (u/2)) (Real.exp (t/2)/2) t := by
  convert ((hasDerivAt_id t).div_const 2).exp using 1 <;> simp [id_eq] <;> ring

private theorem expNegHalf (t : ℝ) :
    HasDerivAt (fun u : ℝ => Real.exp (-u/2)) (-(Real.exp (-t/2)/2)) t := by
  convert (((hasDerivAt_id t).neg).div_const 2).exp using 1 <;> simp [id_eq] <;> ring

private theorem atom_deriv (n : ℕ) (t : ℝ) : HasDerivAt (atom n) (speed n t) t := by
  convert ((expHalf t).div_const (n : ℝ)).sub (expNegHalf t) using 1
  · rfl
  · unfold speed
    ring

private theorem speed_deriv (n : ℕ) (t : ℝ) : HasDerivAt (speed n) (atom n t / 4) t := by
  convert (((expHalf t).div_const (n : ℝ)).add (expNegHalf t)).div_const 2 using 1
  · rfl
  · unfold atom
    ring

private theorem atom_factor (n : ℕ) (t : ℝ) :
    Real.exp (-t/2) * (Real.exp t / n - 1) = atom n t := by
  unfold atom
  rw [mul_sub, mul_one, ← mul_div_assoc, ← Real.exp_add, show -t/2+t = t/2 by ring]

private theorem atom_at_log {n : ℕ} (hn : 0 < n) :
    atom n (Real.log n) = 0 ∧ speed n (Real.log n) = (Real.sqrt n)⁻¹ := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hs := Real.sqrt_pos.mpr hn'
  have hp : Real.exp (Real.log n / 2) = Real.sqrt n := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hn']
    congr 1
    ring
  have hm : Real.exp (-Real.log n/2) = (Real.sqrt n)⁻¹ := by
    rw [show -Real.log n/2 = -(Real.log n/2) by ring, Real.exp_neg, hp]
  have hquot : Real.sqrt n / n = (Real.sqrt n)⁻¹ := by
    calc
      _ = Real.sqrt n / (Real.sqrt n)^2 := by rw [Real.sq_sqrt hn'.le]
      _ = _ := by field_simp [hs.ne']
  simp only [atom, speed, hp, hm, hquot, sub_self, true_and]
  ring

/-- The actual normalized ramp has a positive derivative jump of size 1/√n.
The upper endpoint contributes zero when C and its derivative vanish there. -/
theorem jump {n : ℕ} (hn : 0 < n) {C : ℝ → ℝ} (hC : ContDiff ℝ ∞ C)
    {b : ℝ} (hb : C b = 0) (hb' : deriv C b = 0) :
    (∫ t in Real.log (n : ℝ)..b, Real.exp (-t/2) * (Real.exp t/n-1) * testOperator C t) =
      C (Real.log n) / Real.sqrt n := by
  have hw := wronskian (P := atom n) (V := speed n) (G := fun _ => 0) hC
    (atom_deriv n) (fun t => by simpa using speed_deriv n t) continuous_const (Real.log n) b
  simp_rw [atom_factor]
  simpa only [zero_mul, sub_zero, hb, hb', mul_zero, (atom_at_log hn).1,
    (atom_at_log hn).2, zero_sub, neg_neg, div_eq_mul_inv, mul_comm] using hw

/-- Any finite set of positive indices, including all prime powers in a bounded
window, retains the signed test evaluations. -/
theorem vonMangoldt_jumps (S : Finset ℕ) (hS : ∀ n ∈ S, 0 < n)
    {C : ℝ → ℝ} (hC : ContDiff ℝ ∞ C) {b : ℝ} (hb : C b = 0) (hb' : deriv C b = 0) :
    (∑ n ∈ S, ArithmeticFunction.vonMangoldt n *
      ∫ t in Real.log (n : ℝ)..b, Real.exp (-t/2) * (Real.exp t/n-1) * testOperator C t) =
      ∑ n ∈ S, ArithmeticFunction.vonMangoldt n / Real.sqrt n * C (Real.log n) := by
  apply Finset.sum_congr rfl
  intro n hn
  rw [jump (hS n hn) hC hb hb']
  ring

/-- The smooth part of the normalized remainder is (1+γ-t)exp(t/2).
Its distributional source has density -exp(t/2). -/
theorem smooth_center {C : ℝ → ℝ} (hC : ContDiff ℝ ∞ C) (a b : ℝ)
    (ha : C a = 0) (ha' : deriv C a = 0) (hb : C b = 0) (hb' : deriv C b = 0) :
    (∫ t in a..b, (1+Real.eulerMascheroniConstant-t) * Real.exp (t/2) * testOperator C t) =
      -(∫ t in a..b, Real.exp (t/2) * C t) := by
  let k := 1 + Real.eulerMascheroniConstant
  let P := fun t : ℝ => (k-t)*Real.exp (t/2)
  let V := fun t : ℝ => ((k-t)/2-1)*Real.exp (t/2)
  have hP (t : ℝ) : HasDerivAt P (V t) t := by
    convert ((hasDerivAt_id t).const_sub k).mul (expHalf t) using 1
    · rfl
    · dsimp [V]
      ring
  have hV (t : ℝ) : HasDerivAt V (P t/4 + -Real.exp (t/2)) t := by
    convert ((((hasDerivAt_id t).const_sub k).div_const 2).sub_const 1).mul (expHalf t) using 1
    · rfl
    · dsimp [P]
      ring
  have hw := wronskian hC hP hV (show Continuous (fun t : ℝ => -Real.exp (t/2)) by fun_prop) a b
  have hc := (contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp hC).2).2.continuous
  have hpc : Continuous P := continuous_iff_continuousAt.mpr fun t => (hP t).continuousAt
  have hi : IntervalIntegrable (fun t => P t * testOperator C t) volume a b :=
    (hpc.mul (hc.sub (hC.continuous.div_const 4))).intervalIntegrable a b
  have hj : IntervalIntegrable (fun t : ℝ => Real.exp (t/2) * C t) volume a b :=
    (Continuous.mul (by fun_prop) hC.continuous).intervalIntegrable _ _
  simp only [neg_mul, sub_neg_eq_add, ha, ha', hb, hb', mul_zero, sub_zero] at hw
  rw [intervalIntegral.integral_add hi hj] at hw
  exact eq_neg_of_add_eq_zero_left hw

private def gated (n : ℕ) (t : ℝ) : ℝ := if Real.log n < t then atom n t else 0

private theorem normalized_split {t b : ℝ} (ht : t ≤ b) :
    normalizedRamp t =
      (∑ n ∈ Finset.Icc 1 ⌊Real.exp b⌋₊, ArithmeticFunction.vonMangoldt n * gated n t) +
      (1+Real.eulerMascheroniConstant-t)*Real.exp (t/2) := by
  let S := Finset.Icc 1 ⌊Real.exp b⌋₊
  let s := Finset.Icc 1 ⌊Real.exp t⌋₊
  have hsub : s ⊆ S := Finset.Icc_subset_Icc le_rfl (Nat.floor_mono (Real.exp_le_exp.mpr ht))
  have hsum : Real.exp (-t/2) * (∑ n ∈ s, ArithmeticFunction.vonMangoldt n * (Real.exp t/n-1)) =
      ∑ n ∈ S, ArithmeticFunction.vonMangoldt n * gated n t := by
    rw [Finset.mul_sum]
    calc
      _ = ∑ n ∈ s, ArithmeticFunction.vonMangoldt n * gated n t := by
        apply Finset.sum_congr rfl
        intro n hn
        obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hn
        have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
        have hx := (Real.log_le_iff_le_exp hn').mpr ((Nat.le_floor_iff (Real.exp_pos _).le).mp h2)
        rw [mul_left_comm, atom_factor]
        rcases hx.lt_or_eq with h | h
        · simp [gated, h]
        · subst t
          simp [gated, (atom_at_log (n := n) (by omega)).1]
      _ = _ := by
        apply Finset.sum_subset hsub
        intro n hn hsmall
        have h1 := (Finset.mem_Icc.mp hn).1
        have hh : ¬ Real.log n < t := by
          intro h
          have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
          exact hsmall (Finset.mem_Icc.mpr ⟨h1, (Nat.le_floor_iff (Real.exp_pos _).le).mpr
            ((Real.log_lt_iff_lt_exp hn').mp h).le⟩)
        simp [gated, hh]
  have he : Real.exp (-t/2) * Real.exp t = Real.exp (t/2) := by
    rw [← Real.exp_add, show -t/2+t = t/2 by ring]
  unfold normalizedRamp ramp
  rw [Real.log_exp]
  change _ = (∑ n ∈ S, ArithmeticFunction.vonMangoldt n * gated n t) + _
  rw [← hsum, ← he]
  dsimp [s]
  ring

/-- The signed weak equation on [0,b] for the floor-truncated normalized
remainder itself. Both boundary jets vanish, and the smooth density enters
with a minus sign. -/
theorem normalizedRamp_weak {b : ℝ} (hpos : 0 ≤ b) {C : ℝ → ℝ} (hC : ContDiff ℝ ∞ C)
    (ha : C 0 = 0) (ha' : deriv C 0 = 0) (hb : C b = 0) (hb' : deriv C b = 0) :
    (∫ t in (0 : ℝ)..b, normalizedRamp t * testOperator C t) =
      (∑ n ∈ Finset.Icc 1 ⌊Real.exp b⌋₊,
        ArithmeticFunction.vonMangoldt n / Real.sqrt n * C (Real.log n)) -
      ∫ t in (0 : ℝ)..b, Real.exp (t/2)*C t := by
  let S := Finset.Icc 1 ⌊Real.exp b⌋₊
  let packet := fun (n : ℕ) => (Set.Ioi (Real.log (n : ℝ))).indicator
    (fun t : ℝ => atom n t * testOperator C t)
  have hL : Continuous (testOperator C) :=
    (contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp hC).2).2.continuous.sub
      (hC.continuous.div_const 4)
  have hi (n : ℕ) (_ : n ∈ S) : IntervalIntegrable
      (fun t => ArithmeticFunction.vonMangoldt n * packet n t) volume 0 b := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hpos]
    have hc : Continuous (fun t => atom n t * testOperator C t) :=
      (continuous_iff_continuousAt.mpr fun t => (atom_deriv n t).continuousAt).mul hL
    exact (((intervalIntegrable_iff_integrableOn_Ioc_of_le hpos).mp
      (hc.intervalIntegrable 0 b)).indicator measurableSet_Ioi).const_mul _
  have hc : Continuous (fun t => (1+Real.eulerMascheroniConstant-t)*Real.exp (t/2)*testOperator C t) :=
    (Continuous.mul (by fun_prop) (by fun_prop)).mul hL
  have hval (n : ℕ) (hn : n ∈ S) :
      (∫ t in (0 : ℝ)..b, packet n t) = C (Real.log n) / Real.sqrt n := by
    obtain ⟨h1,h2⟩ := Finset.mem_Icc.mp hn
    have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hlo := Real.log_nonneg (show 1 ≤ (n : ℝ) by exact_mod_cast h1)
    have hhi := (Real.log_le_iff_le_exp hn').mpr ((Nat.le_floor_iff (Real.exp_pos _).le).mp h2)
    rw [← jump (n := n) (by omega) hC hb hb', intervalIntegral.integral_of_le hpos,
      intervalIntegral.integral_of_le hhi]
    change (∫ t in Set.Ioc 0 b, (Set.Ioi _).indicator _ t) = _
    rw [setIntegral_indicator measurableSet_Ioi]
    have hioc : Set.Ioc 0 b ∩ Set.Ioi (Real.log n) = Set.Ioc (Real.log n) b := by
      ext t
      change ((0 < t ∧ t ≤ b) ∧ Real.log n < t) ↔ _
      exact ⟨fun h => ⟨h.2,h.1.2⟩, fun h => ⟨⟨hlo.trans_lt h.1,h.2⟩,h.1⟩⟩
    simp only [hioc, atom_factor]
  have heq : (∫ t in (0 : ℝ)..b, normalizedRamp t * testOperator C t) =
      ∫ t in (0 : ℝ)..b,
        (∑ n ∈ S, ArithmeticFunction.vonMangoldt n * packet n t) +
          (1 + Real.eulerMascheroniConstant-t)*Real.exp (t/2)*testOperator C t := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le hpos] at ht
    change normalizedRamp t * testOperator C t =
      (∑ n ∈ S, ArithmeticFunction.vonMangoldt n * packet n t) +
        (1 + Real.eulerMascheroniConstant-t)*Real.exp (t/2)*testOperator C t
    rw [normalized_split ht.2, add_mul, Finset.sum_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro n _
    by_cases hx : Real.log (n : ℝ) < t <;> simp [gated, packet, Set.mem_Ioi, hx, mul_assoc]
  have hisum : IntervalIntegrable (fun t => ∑ n ∈ S, ArithmeticFunction.vonMangoldt n * packet n t)
      volume 0 b := by
    convert IntervalIntegrable.sum S hi using 1
    funext t
    simp only [Finset.sum_apply]
  rw [heq, intervalIntegral.integral_add hisum
    (hc.intervalIntegrable _ _), intervalIntegral.integral_finsetSum hi, smooth_center hC 0 b ha ha' hb hb']
  rw [sub_eq_add_neg]
  congr 1
  apply Finset.sum_congr rfl
  intro n hn
  rw [intervalIntegral.integral_const_mul, hval n hn]
  ring

end HilbertPolya.Weil.PrimeJumps
