import HilbertPolya.GammaLocalization
import HilbertPolya.GammaPeak
import HilbertPolya.ArithmeticMoments

noncomputable section
open MeasureTheory Set
namespace HilbertPolya.Weil

/-- The local mass conclusion (5), with the radius and exponent fixed
before arbitrarily large Y and with one bound throughout each good interval. -/
theorem local_mass_windows (hw : SparsePrimeWindows) (hm : ∃ M, ∀ j : ℕ, |signedRampMoment j| ≤ M)
    {ε B : ℝ} (hε : 0 < ε) (hB : 0 ≤ B) :
    ∃ C ≥ (0 : ℝ), ∀ Y₀ : ℝ, ∃ Y ≥ Y₀, ∀ T ∈ Icc ((6/5)*Y) ((61/50)*Y),
      (∫ t in Icc (T-B) (T+B), |normalizedRamp t|) ≤ C*Real.exp (ε*T) := by
  obtain ⟨M, hM⟩ := hm
  let L := peakConstant * Real.exp (3*(momentRate*B+1))
  let A := 2 + 2*rampGrowthConstant*(1+3150/2599) + |M|
  let Tmin := (2*(momentRate*B+1)+1)/momentRate
  have hL : 0 ≤ L := mul_nonneg peakConstant_pos.le (Real.exp_pos _).le
  have hK : 0 ≤ rampGrowthConstant := by unfold rampGrowthConstant; positivity
  have hA : 0 ≤ A := by unfold A; positivity
  refine ⟨L*A*(2/ε), by positivity, ?_⟩
  intro Y₀
  obtain ⟨Y,hY0,hwin⟩ := normalized_windows hw (η := ε/4) (by positivity)
    (max (max Y₀ B) Tmin)
  have hB' : B ≤ Y := ((le_max_right Y₀ B).trans (le_max_left _ _)).trans hY0
  have hY : 0 ≤ Y := hB.trans hB'
  refine ⟨Y, ((le_max_left Y₀ B).trans (le_max_left _ _)).trans hY0, ?_⟩
  intro T hT
  have hYT : Y ≤ T := by linarith [hT.1]
  have hT₀ : 0 ≤ T := hY.trans hYT
  have hlarge : Tmin ≤ T := ((le_max_right _ _).trans hY0).trans hYT
  let j := ⌊momentRate*T⌋₊
  let S := Icc (T-B) (T+B)
  have hsub : S ⊆ Ici 0 := fun t ht => by
    change 0 ≤ t
    linarith [ht.1]
  have hI := (integrable_weighted_abs j).mono_set hsub
  have hpt (t : ℝ) (ht : t ∈ S) : |normalizedRamp t| ≤ (L*T) * (|normalizedRamp t| * gammaWeight j t) := by
    have hpeak := gammaWeight_lower_on_window hB hlarge ht
    change 1 ≤ L*T*gammaWeight j t at hpeak
    calc
      _ = |normalizedRamp t| * 1 := (mul_one _).symm
      _ ≤ _ := (mul_le_mul_of_nonneg_left hpeak (abs_nonneg _)).trans_eq (by ring)
  have hmono : IntegrableOn (fun t => |normalizedRamp t|) S := by
    apply (hI.const_mul (L*T)).mono' (continuous_abs.measurable.comp measurable_normalizedRamp).aestronglyMeasurable
    filter_upwards [ae_restrict_mem (measurableSet_Icc : MeasurableSet S)] with t ht
    simpa only [Real.norm_eq_abs, Function.comp_apply, abs_abs] using hpt t ht
  have hloc := setIntegral_mono_on hmono (hI.const_mul (L*T)) measurableSet_Icc hpt
  rw [integral_const_mul] at hloc
  have hloc' := setIntegral_mono_set (integrable_weighted_abs j)
    (ae_restrict_mem measurableSet_Ici |>.mono fun t ht => mul_nonneg (abs_nonneg _) (gammaWeight_nonneg j ht))
    (ae_of_all _ hsub)
  have hW := gamma_absolute_window (M := M) (η := ε/4) hY (by positivity) hT
    (fun t ht => hwin t ⟨ht.1, by linarith [ht.2]⟩) hM
  have ht1 : (ε/4)*(3*Y/2) ≤ ε*T/2 := by nlinarith [mul_nonneg hε.le (sub_nonneg.mpr hYT)]
  have ht2 : -Y/100 ≤ ε*T/2 := by nlinarith [mul_nonneg hε.le hT₀]
  have e := Real.one_le_exp (show 0 ≤ ε*T/2 by positivity)
  have hmass : (∫ t in Ici (0 : ℝ), |normalizedRamp t| * gammaWeight j t) ≤ A * Real.exp (ε*T/2) := by
    apply hW.trans
    have b1 := Real.exp_le_exp.mpr ht1
    have b2 := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ht2)
      (show 0 ≤ 2*rampGrowthConstant*(1+3150/2599) by positivity)
    dsimp only [A]
    nlinarith [le_abs_self M, mul_nonneg (abs_nonneg M) (sub_nonneg.mpr e)]
  have htime : T ≤ (2/ε)*Real.exp (ε*T/2) := by
    calc
      T = (2/ε)*(ε*T/2) := by field_simp [hε.ne'] <;> ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith only [Real.add_one_le_exp (ε*T/2)]) (by positivity)
  calc
    _ ≤ (L*T)* (∫ t in Ici (0 : ℝ), |normalizedRamp t| * gammaWeight j t) :=
      hloc.trans (mul_le_mul_of_nonneg_left hloc' (mul_nonneg hL hT₀))
    _ ≤ (L*T)*(A * Real.exp (ε*T/2)) := mul_le_mul_of_nonneg_left hmass (mul_nonneg hL hT₀)
    _ ≤ (L*((2/ε)*Real.exp (ε*T/2)))*(A*Real.exp (ε*T/2)) := by gcongr
    _ = _ := by
      rw [show Real.exp (ε*T) = Real.exp (ε*T/2)*Real.exp (ε*T/2) by
        rw [← Real.exp_add]; congr 1; ring]
      ring

/-- The signed moment and low-height disk conditions have been discharged. -/
theorem arithmetic_local_mass_windows (hw : SparsePrimeWindows) {ε B : ℝ}
    (hε : 0 < ε) (hB : 0 ≤ B) :
    ∃ C ≥ (0 : ℝ), ∀ Y₀ : ℝ, ∃ Y ≥ Y₀, ∀ T ∈ Icc ((6/5)*Y) ((61/50)*Y),
      (∫ t in Icc (T-B) (T+B), |normalizedRamp t|) ≤ C*Real.exp (ε*T) :=
  local_mass_windows hw signedRampMoment_uniform_arithmetic hε hB

end HilbertPolya.Weil
