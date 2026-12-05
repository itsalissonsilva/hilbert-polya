import HilbertPolya.PrimeWindow
import Mathlib.Analysis.Complex.Liouville
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic.FieldSimp

noncomputable section
open MeasureTheory Metric
namespace HilbertPolya.Weil

/-- Global growth needed on the tails of the gamma windows in (4). -/
theorem normalizedRamp_global_bound {t : ℝ} (ht : 0 ≤ t) :
    |normalizedRamp t| ≤ Real.exp (t / 2) *
      (t * (2 + t) + |1 + Real.eulerMascheroniConstant|) := by
  let x := Real.exp t
  have hx : 1 ≤ x := Real.one_le_exp ht
  have hx0 : 0 ≤ x := by linarith
  let s := Finset.Icc 1 ⌊x⌋₊
  let A := ∑ n ∈ s, ArithmeticFunction.vonMangoldt n * (x / n - 1)
  have hn (n : ℕ) (h : n ∈ s) : 0 < (n : ℝ) ∧ (n : ℝ) ≤ x := by
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp h
    exact ⟨by exact_mod_cast (show 0 < n from h1), (by exact_mod_cast h2 : (n : ℝ) ≤ ⌊x⌋₊).trans
      (Nat.floor_le hx0)⟩
  have hA0 : 0 ≤ A := by
    apply Finset.sum_nonneg
    intro n hn'
    obtain ⟨hp, hle⟩ := hn n hn'
    exact mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (sub_nonneg.mpr ((one_le_div hp).mpr hle))
  have hlog : Real.log x = t := Real.log_exp _
  have hA : A ≤ (t * x) * (1 + t) := by
    calc
      A ≤ ∑ n ∈ s, (t * x) * (n : ℝ)⁻¹ := by
        apply Finset.sum_le_sum
        intro n hn'
        obtain ⟨hp, hle⟩ := hn n hn'
        have hm := ArithmeticFunction.vonMangoldt_le_log (n := n)
        have hm' : ArithmeticFunction.vonMangoldt n ≤ t :=
          hm.trans ((Real.log_le_log hp hle).trans_eq hlog)
        rw [mul_assoc, ← div_eq_mul_inv]
        exact (mul_le_mul_of_nonneg_left (by linarith : x / n - 1 ≤ x / n)
          ArithmeticFunction.vonMangoldt_nonneg).trans (mul_le_mul_of_nonneg_right hm' (div_nonneg hx0 hp.le))
      _ = (t * x) * ∑ n ∈ s, (n : ℝ)⁻¹ := (Finset.mul_sum ..).symm
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (mul_nonneg ht hx0)
        simpa [s, harmonic_eq_sum_Icc, hlog] using harmonic_floor_le_one_add_log x hx
  have hraw : |ramp x| ≤ x * (t * (2 + t) + |1 + Real.eulerMascheroniConstant|) := by
    change |A - x * Real.log x + (1 + Real.eulerMascheroniConstant) * x| ≤ _
    rw [hlog]
    calc
      _ ≤ (|A| + |x * t|) + |(1 + Real.eulerMascheroniConstant) * x| :=
        (abs_add_le ..).trans (add_le_add_left (by simpa [sub_eq_add_neg] using abs_add_le A (-(x * t))) _)
      _ ≤ _ := by
        rw [abs_of_nonneg hA0, abs_of_nonneg (mul_nonneg hx0 ht), abs_mul, abs_of_nonneg hx0]
        linarith only [hA]
  rw [normalizedRamp, abs_mul, abs_of_pos (Real.exp_pos _)]
  refine (mul_le_mul_of_nonneg_left hraw (Real.exp_pos _).le).trans_eq ?_
  rw [← mul_assoc, show Real.exp (-t / 2) * x = Real.exp (t / 2) by
    dsimp [x]; rw [← Real.exp_add]; congr 1; ring]

/-- Rate in the gamma weights used in the signed prime-window argument. -/
def momentRate : ℝ := 63 / 2

def signedRampMoment (j : ℕ) : ℝ :=
  ∫ t in Set.Ici (0 : ℝ), normalizedRamp t *
    (momentRate ^ (j + 1) / j.factorial * t ^ j * Real.exp (-momentRate * t))

/-- The finite disk used for (3) only reaches the critical strip at low height. -/
theorem ramp_disk_low_height {z : ℂ} (hz : z ∈ closedBall (32 : ℂ) momentRate)
    (hx : z.re ≤ 1) : 1 / 2 ≤ z.re ∧ |z.im| < 6 := by
  have hd : ‖z - 32‖ ≤ momentRate := by simpa [mem_closedBall, dist_eq_norm] using hz
  have hd2 := pow_le_pow_left₀ (norm_nonneg (z - 32)) hd 2
  rw [Complex.sq_norm] at hd2
  norm_num [Complex.normSq_apply, momentRate, Complex.sub_re, Complex.sub_im] at hd2
  constructor
  · have hh := (abs_le.mp ((Complex.abs_re_le_norm (z - 32)).trans hd)).1
    norm_num [momentRate, Complex.sub_re] at hh
    linarith
  · have h31 : (31 : ℝ) ^ 2 ≤ (32 - z.re) ^ 2 := by
      exact pow_le_pow_left₀ (by norm_num) (by linarith) 2
    by_contra! hh
    have hh2 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 6) hh 2
    rw [sq_abs] at hh2
    nlinarith

/-- Cauchy's estimate converts the actual signed ramp moments to a single
constant uniform in their order. The derivative identity and the analytic
continuation of the ramp transform on this one finite disk are inputs. -/
theorem signedRampMoment_uniform {F : ℂ → ℂ}
    (hF : DiffContOnCl ℂ F (ball 32 momentRate))
    (hder : ∀ j : ℕ, |signedRampMoment j| =
      (momentRate ^ (j + 1) / j.factorial) * ‖iteratedDeriv j F 32‖) :
    ∃ C : ℝ, ∀ j : ℕ, |signedRampMoment j| ≤ C := by
  have hb : 0 < momentRate := by norm_num [momentRate]
  have hc : ContinuousOn F (sphere 32 momentRate) := hF.continuousOn.mono
    (by rw [closure_ball _ hb.ne']; exact sphere_subset_closedBall)
  obtain ⟨w, _, hmax⟩ := (isCompact_sphere (32 : ℂ) momentRate).exists_isMaxOn
    (NormedSpace.sphere_nonempty.mpr hb.le) (continuous_norm.comp_continuousOn hc)
  refine ⟨momentRate * ‖F w‖, fun j => ?_⟩
  rw [hder]
  have hj : (0 : ℝ) < j.factorial := by exact_mod_cast Nat.factorial_pos j
  calc
    _ ≤ (momentRate ^ (j + 1) / j.factorial) * (j.factorial * ‖F w‖ / momentRate ^ j) :=
      mul_le_mul_of_nonneg_left
        (Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le j hb hF hmax) (by positivity)
    _ = _ := by rw [pow_succ]; field_simp [ne_of_gt hb, ne_of_gt hj]

end HilbertPolya.Weil
