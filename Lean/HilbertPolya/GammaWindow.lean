import HilbertPolya.RampTransform
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Stirling

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace HilbertPolya.Weil

def gammaWeight (j : ℕ) (t : ℝ) :=
  momentRate^(j+1) / j.factorial * t^j * Real.exp (-momentRate*t)

theorem gammaWeight_nonneg (j : ℕ) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ gammaWeight j t := by
  unfold gammaWeight momentRate
  positivity

private theorem gamma_tilt_fun (j : ℕ) (r t : ℝ) :
    gammaWeight j t * Real.exp (r*t) =
    (momentRate^(j+1)/j.factorial) * (t^j * Real.exp (-(momentRate-r)*t)) := by
  unfold gammaWeight
  rw [mul_assoc _ (Real.exp _), ← Real.exp_add]
  rw [show -momentRate*t+r*t = -(momentRate-r)*t by ring]
  ring

theorem integrable_gamma_tilt (j : ℕ) {r : ℝ} (hr : r < momentRate) :
    IntegrableOn (fun t : ℝ => gammaWeight j t * Real.exp (r*t)) (Ici 0) := by
  simp_rw [gamma_tilt_fun]
  apply Integrable.const_mul
  apply Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi
  simpa using (integrableOn_rpow_mul_exp_neg_mul_rpow (s := (j : ℝ)) (p := 1)
    (by linarith [Nat.cast_nonneg (α := ℝ) j]) (by norm_num) (sub_pos.mpr hr))

/-- The exponential moment used on each discarded half-line is exact. -/
theorem integral_gamma_tilt (j : ℕ) {r : ℝ} (hr : r < momentRate) :
    (∫ t in Ici (0 : ℝ), gammaWeight j t * Real.exp (r*t)) =
      (momentRate/(momentRate-r))^(j+1) := by
  simp_rw [gamma_tilt_fun]
  rw [integral_const_mul, integral_Ici_eq_integral_Ioi]
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi
    (a := (j : ℝ)+1) (r := momentRate-r) (by positivity) (sub_pos.mpr hr)
  simp only [add_sub_cancel_right, Real.rpow_natCast, Real.Gamma_nat_eq_factorial] at h
  simp_rw [← neg_mul] at h
  rw [h, show (j : ℝ)+1 = ((j+1 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, div_pow]
  simp only [div_pow, one_pow]
  field_simp [Nat.factorial_ne_zero, ne_of_gt (sub_pos.mpr hr)]

theorem integral_gammaWeight (j : ℕ) : (∫ t in Ici (0 : ℝ), gammaWeight j t) = 1 := by
  simpa [momentRate] using integral_gamma_tilt j (r := 0) (by norm_num [momentRate])

def rampGrowthConstant : ℝ := 20200 + |1+Real.eulerMascheroniConstant|

theorem normalizedRamp_tilt_bound {t : ℝ} (ht : 0 ≤ t) :
    |normalizedRamp t| ≤ rampGrowthConstant * Real.exp ((51/100)*t) := by
  let y := t/100
  have hy : 0 ≤ y := by dsimp [y]; positivity
  have he := Real.one_le_exp hy
  have h1 := Real.pow_div_factorial_le_exp y hy 1
  have h2 := Real.pow_div_factorial_le_exp y hy 2
  norm_num [y, Nat.factorial] at h1 h2
  have hP : t*(2+t) + |1+Real.eulerMascheroniConstant| ≤ rampGrowthConstant * Real.exp y := by
    dsimp [rampGrowthConstant, y] at *
    nlinarith [mul_nonneg (abs_nonneg (1+Real.eulerMascheroniConstant)) (sub_nonneg.mpr he)]
  refine (normalizedRamp_global_bound ht).trans ((mul_le_mul_of_nonneg_left hP (Real.exp_pos _).le).trans_eq ?_)
  rw [mul_left_comm, ← Real.exp_add]
  dsimp [y]
  congr 2
  ring

private theorem log_lower_tilt : Real.log (3150/3799) ≤ -(93/500) := by
  have h := Real.exp_bound' (x := 93/500) (n := 4) (by norm_num) (by norm_num) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  have he : Real.exp (93/500) ≤ 3799/3150 := by linarith
  have hl := (Real.le_log_iff_exp_le (by norm_num : (0:ℝ) < 3799/3150)).mpr he
  rw [show (3150/3799 : ℝ) = (3799/3150)⁻¹ by norm_num, Real.log_inv]
  linarith

private theorem log_upper_tilt : Real.log (3150/2599) ≤ 97/500 := by
  apply (Real.log_le_iff_le_exp (by norm_num)).mpr
  have h := Real.sum_le_exp_of_nonneg (x := 97/500) (by norm_num) 4
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith

theorem lower_gamma_tilt_bound {Y T : ℝ} (hY : 0 ≤ Y) (hT : (6/5)*Y ≤ T) :
    Real.exp (7*Y) * (3150/3799)^(⌊momentRate*T⌋₊+1) ≤ Real.exp (-Y/100) := by
  let j := ⌊momentRate*T⌋₊
  have hpow := Real.exp_nat_mul (Real.log (3150/3799)) (j+1)
  rw [Real.exp_log (by norm_num)] at hpow
  rw [← hpow, ← Real.exp_add, Real.exp_le_exp]
  have hj : momentRate*T < (j : ℝ)+1 := Nat.lt_floor_add_one _
  rw [Nat.cast_add, Nat.cast_one]
  dsimp [momentRate] at hj
  nlinarith [mul_nonneg (show 0 ≤ (j:ℝ)+1 by positivity) (sub_nonneg.mpr log_lower_tilt)]

theorem upper_gamma_tilt_bound {Y T : ℝ} (hY : 0 ≤ Y) (hT₀ : 0 ≤ T) (hT : T ≤ (61/50)*Y) :
    Real.exp (-(15/2)*Y) * (3150/2599)^(⌊momentRate*T⌋₊+1) ≤ (3150/2599)*Real.exp (-Y/100) := by
  let j := ⌊momentRate*T⌋₊
  change _ * (3150/2599)^(j+1) ≤ _
  rw [pow_succ, ← mul_assoc, mul_comm (3150/2599 : ℝ)]
  apply mul_le_mul_of_nonneg_right _ (by norm_num)
  have hpow := Real.exp_nat_mul (Real.log (3150/2599)) j
  rw [Real.exp_log (by norm_num)] at hpow
  rw [← hpow, ← Real.exp_add, Real.exp_le_exp]
  have hj : (j:ℝ) ≤ momentRate*T := Nat.floor_le (mul_nonneg (by norm_num [momentRate]) hT₀)
  dsimp [momentRate] at hj
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) j) (sub_nonneg.mpr log_upper_tilt)]

end HilbertPolya.Weil
