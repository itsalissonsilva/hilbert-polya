import HilbertPolya.LocalRampMass
import HilbertPolya.LaggedPrimeTest

noncomputable section
open MeasureTheory Filter Set Complex
open scoped Topology
namespace HilbertPolya.Weil

private theorem integrableOn_abs_ramp {a b : ℝ} (ha : 0 ≤ a) :
    IntegrableOn (fun t => |normalizedRamp t|) (Icc a b) := by
  have hi : IntegrableOn (fun t : ℝ => rampGrowthConstant * Real.exp ((51/100)*t)) (Icc a b) :=
    (Continuous.integrableOn_Icc (by fun_prop))
  apply hi.mono' (continuous_abs.measurable.comp measurable_normalizedRamp).aestronglyMeasurable
  filter_upwards [ae_restrict_mem (measurableSet_Icc : MeasurableSet (Icc a b))] with t ht
  rw [Real.norm_eq_abs,Function.comp_apply,abs_abs]
  exact normalizedRamp_tilt_bound (ha.trans ht.1)

/-- The one-sided ramp windows control the actual translated Weil form for
each complex smooth pole-free test, with one constant throughout each window. -/
theorem actual_primeCorrelation_windows (hw : SparsePrimeWindows) (f : tests)
    (ε : ℝ) (hε : 0 < ε) : ∃ (C : ℝ) (U : ℕ → ℝ),
      (∀ n, 0 ≤ U n) ∧ Tendsto U atTop atTop ∧
      ∀ n, ∀ u ∈ Icc (120/121*U n) (122/121*U n),
        |primeCorrelation f u| ≤ C * Real.exp (ε*u) := by
  obtain ⟨R,hR,Q,hQ,hjump⟩ := lagged_prime_jump_identity f
  obtain ⟨C,hC,hwin⟩ := arithmetic_local_mass_windows hw hε hR
  let A : ℝ := ∫ ξ, ‖archTerm f f ξ‖
  have hA : 0 ≤ A := integral_nonneg (fun _ => norm_nonneg _)
  have harch (u : ℝ) : |(∫ ξ, archTerm (translateTest u f) f ξ).re| ≤ A := by
    apply (Complex.abs_re_le_norm _).trans
    apply (norm_integral_le_integral_norm _).trans_eq
    apply integral_congr_ae
    filter_upwards with ξ
    rw [arch_shift_phase]
    simp [Complex.norm_exp,Complex.mul_re,Complex.mul_im]
  have each (n : ℕ) := hwin (max (n : ℝ) (R+1))
  choose Y hY hgood using each
  let U := fun n : ℕ => (121/100)*Y n
  have hyn (n : ℕ) : (n : ℝ) ≤ Y n := (le_max_left _ _).trans (hY n)
  have hYr (n : ℕ) : R+1 ≤ Y n := (le_max_right _ _).trans (hY n)
  have hyn' (n : ℕ) : 0 ≤ Y n := (Nat.cast_nonneg n).trans (hyn n)
  refine ⟨A+Q*C,U,(fun n => mul_nonneg (by norm_num) (hyn' n)),?_,?_⟩
  · exact tendsto_atTop_mono (fun n => show (n : ℝ) ≤ U n by
      dsimp [U]; linarith [hyn n,hyn' n]) tendsto_natCast_atTop_atTop
  intro n u hu
  have hu' : u ∈ Icc ((6/5)*Y n) ((61/50)*Y n) := by
    dsimp [U] at hu
    constructor <;> linarith [hu.1,hu.2]
  have hRu : R < u := by linarith [hu'.1,hYr n,hyn' n]
  obtain ⟨he,hq⟩ := hjump u hRu
  have hp : |(∑' m, primeTerm (translateTest u f) f m).re| ≤ Q * (C*Real.exp (ε*u)) := by
    rw [he]
    have hmono : ‖∫ t in Icc (u-R) (u+R),
        normalizedRamp t * PrimeJumps.testOperator (lagTest f) (t-u)‖ ≤
        ∫ t in Icc (u-R) (u+R), Q * |normalizedRamp t| := by
      apply norm_integral_le_of_norm_le ((integrableOn_abs_ramp (b := u+R) (sub_nonneg.mpr hRu.le)).const_mul Q)
      filter_upwards with t
      rw [Real.norm_eq_abs,abs_mul,mul_comm Q]
      exact mul_le_mul_of_nonneg_left (hq _) (abs_nonneg _)
    rw [Real.norm_eq_abs,integral_const_mul] at hmono
    exact hmono.trans (mul_le_mul_of_nonneg_left (hgood n u hu') hQ)
  have h1 := Real.one_le_exp (mul_nonneg hε.le (hR.trans hRu.le))
  change |(form (translateTest u f).val f.val).re| ≤ _
  rw [form_terms,Complex.sub_re]
  calc
    _ ≤ |(∫ ξ, archTerm (translateTest u f) f ξ).re| + |(∑' m, primeTerm (translateTest u f) f m).re| := by
      exact norm_sub_le ((∫ ξ, archTerm (translateTest u f) f ξ).re)
        ((∑' m, primeTerm (translateTest u f) f m).re)
    _ ≤ A+Q*(C*Real.exp (ε*u)) := add_le_add (harch u) hp
    _ ≤ (A+Q*C)*Real.exp (ε*u) := by nlinarith only [mul_nonneg hA (sub_nonneg.mpr h1)]

end HilbertPolya.Weil
