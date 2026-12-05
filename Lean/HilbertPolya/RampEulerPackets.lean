import HilbertPolya.PrimeWindow
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence

noncomputable section
open Complex Filter MeasureTheory Set
open scoped Topology
namespace HilbertPolya.Weil

def rampPacket (n : ℕ) (t : ℝ) : ℝ :=
  ArithmeticFunction.vonMangoldt n * max (Real.exp t / n - 1) 0

def weightedRampPacket (s : ℂ) (n : ℕ) (t : ℝ) : ℂ :=
  (rampPacket n t : ℂ) * exp (-s*t)

private def lambdaC (n : ℕ) : ℂ := ArithmeticFunction.vonMangoldt n

private theorem packet_nonneg (n : ℕ) (t : ℝ) : 0 ≤ rampPacket n t :=
  mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (le_max_right _ _)

/-- At each log-position only finitely many ramps contribute. -/
theorem tsum_rampPacket (t : ℝ) :
    ∑' n, rampPacket n t = ∑ n ∈ Finset.Icc 1 ⌊Real.exp t⌋₊,
      ArithmeticFunction.vonMangoldt n * (Real.exp t / n - 1) := by
  rw [tsum_eq_sum (s := Finset.Icc 1 ⌊Real.exp t⌋₊) (f := fun n => rampPacket n t) ?_]
  · apply Finset.sum_congr rfl
    intro n hn
    obtain ⟨hn1, hn2⟩ := Finset.mem_Icc.mp hn
    have hp : (0 : ℝ) < n := by exact_mod_cast (show 0 < n from hn1)
    have h := (Nat.le_floor_iff (Real.exp_pos t).le).mp hn2
    simp [rampPacket, max_eq_left (sub_nonneg.mpr ((one_le_div hp).mpr h))]
  · intro n hn
    rcases eq_or_ne n 0 with rfl | hn0
    · simp [rampPacket]
    · have hp : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn0
      have hx : Real.exp t < n := by
        by_contra! hx
        exact hn (Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hn0, (Nat.le_floor_iff (Real.exp_pos _).le).mpr hx⟩)
      simp [rampPacket, max_eq_right (sub_nonpos.mpr ((div_le_one hp).mpr hx.le))]

private theorem weighted_indicator {n : ℕ} (hn : n ≠ 0) (s : ℂ) : weightedRampPacket s n =
    (Ioi (Real.log n)).indicator (fun t : ℝ =>
      lambdaC n * (exp ((1-s)*t) / n - exp (-s*t))) := by
  funext t
  have hp : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  by_cases ht : Real.log n < t
  · rw [indicator_of_mem (show t ∈ Ioi (Real.log n) from ht)]
    have hx := Real.exp_lt_exp.mpr ht
    rw [Real.exp_log hp] at hx
    rw [weightedRampPacket, rampPacket, max_eq_left (sub_nonneg.mpr ((one_le_div hp).mpr hx.le))]
    simp only [Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_one,
      Complex.ofReal_natCast, Complex.ofReal_exp, lambdaC]
    rw [show (1-s)*(t : ℂ) = t + (-s*t) by ring, Complex.exp_add]
    ring
  · rw [indicator_of_notMem (show t ∉ Ioi (Real.log n) from ht)]
    have hx := Real.exp_le_exp.mpr (le_of_not_gt ht)
    rw [Real.exp_log hp] at hx
    simp [weightedRampPacket, rampPacket, max_eq_right (sub_nonpos.mpr ((div_le_one hp).mpr hx))]

private theorem weighted_integrable (s : ℂ) (hs : 1 < s.re) (n : ℕ) :
    Integrable (weightedRampPacket s n) := by
  by_cases hn : n = 0
  · subst n
    rw [show weightedRampPacket s 0 = 0 by funext t; simp [weightedRampPacket, rampPacket]]
    exact integrable_zero _ _ _
  · rw [weighted_indicator hn]
    apply IntegrableOn.integrable_indicator _ measurableSet_Ioi
    exact (((integrableOn_exp_mul_complex_Ioi (a := 1-s) (by simpa using sub_neg.mpr hs) _).div_const
      (n : ℂ)).sub (integrableOn_exp_mul_complex_Ioi (a := -s) (by simp; linarith) _)).const_mul _

theorem integral_weightedRampPacket {s : ℂ} (hs : 1 < s.re) (n : ℕ) :
    (∫ t, weightedRampPacket s n t) = LSeries.term lambdaC s n / (s*(s-1)) := by
  by_cases hn : n = 0
  · subst n
    simp [weightedRampPacket, rampPacket]
  have hp : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  have hne : s ≠ 0 := by rintro rfl; norm_num at hs
  have hne1 : s ≠ 1 := by rintro rfl; norm_num at hs
  have hA : (1-s).re < 0 := by simpa using sub_neg.mpr hs
  have hB : (-s).re < 0 := by simp; linarith
  have hlog : exp ((Real.log (n : ℝ) : ℝ) : ℂ) = n := by
    rw [← Complex.ofReal_exp, Real.exp_log hp]; simp
  have hpow : exp (-s * (Real.log (n : ℝ) : ℂ)) = ((n : ℂ)^s)⁻¹ := by
    rw [Complex.cpow_def_of_ne_zero hnC, ← Complex.exp_neg, ← Complex.natCast_log]
    congr 1
    ring
  rw [weighted_indicator hn, integral_indicator measurableSet_Ioi, integral_const_mul,
    integral_sub ((integrableOn_exp_mul_complex_Ioi hA _).div_const _)
      (integrableOn_exp_mul_complex_Ioi hB _), integral_div, integral_exp_mul_complex_Ioi hA,
    integral_exp_mul_complex_Ioi hB, show (1-s)*(Real.log (n : ℝ) : ℂ) =
      (Real.log (n : ℝ) : ℂ) + -s*(Real.log (n : ℝ) : ℂ) by ring, Complex.exp_add,
    hlog, hpow, LSeries.term_of_ne_zero hn]
  have hpC : (n : ℂ)^s ≠ 0 := by rw [Complex.cpow_def_of_ne_zero hnC]; apply Complex.exp_ne_zero
  field_simp [hnC, hne, sub_ne_zero.mpr hne1, sub_ne_zero.mpr hne1.symm, hpC]
  <;> ring

private theorem packet_norm_complex (s : ℂ) (n : ℕ) (t : ℝ) :
    (‖weightedRampPacket s n t‖ : ℂ) = weightedRampPacket (s.re : ℂ) n t := by
  simp only [weightedRampPacket, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (packet_nonneg _ _), Complex.norm_exp, Complex.mul_re, Complex.neg_re,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, Complex.ofReal_mul,
    Complex.ofReal_exp, Complex.ofReal_neg]

theorem integral_sum_weightedRampPacket {s : ℂ} (hs : 1 < s.re) :
    (∫ t, ∑' n, weightedRampPacket s n t) =
      (-deriv riemannZeta s / riemannZeta s) / (s*(s-1)) := by
  have hz : LSeriesSummable lambdaC (s.re : ℂ) := ArithmeticFunction.LSeriesSummable_vonMangoldt hs
  have habs : Summable (fun n => ∫ t, ‖weightedRampPacket s n t‖) := by
    apply (Complex.summable_ofReal (L := SummationFilter.unconditional ℕ)).mp
    have he (n : ℕ) : ((∫ t, ‖weightedRampPacket s n t‖ : ℝ) : ℂ) =
        LSeries.term lambdaC (s.re : ℂ) n / ((s.re : ℂ)*((s.re : ℂ)-1)) := by
      rw [← integral_complex_ofReal, show (fun t => (‖weightedRampPacket s n t‖ : ℂ)) =
        weightedRampPacket (s.re : ℂ) n from funext (packet_norm_complex s n)]
      exact integral_weightedRampPacket (s := (s.re : ℂ)) hs n
    simp_rw [he]
    exact hz.div_const _
  rw [← integral_tsum_of_summable_integral_norm (weighted_integrable s hs) habs]
  simp_rw [integral_weightedRampPacket hs]
  rw [tsum_div_const, ← ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs]
  rfl

end HilbertPolya.Weil
