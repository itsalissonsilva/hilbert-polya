import HilbertPolya.GammaWindow

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace HilbertPolya.Weil

private def tiltEnvelope (Y : ℝ) (j : ℕ) (t : ℝ) : ℝ :=
  rampGrowthConstant * (Real.exp (7*Y) * (gammaWeight j t * Real.exp ((-649/100)*t)) +
    Real.exp (-(15/2)*Y) * (gammaWeight j t * Real.exp ((551/100)*t)))

private theorem growth_nonneg : 0 ≤ rampGrowthConstant := by unfold rampGrowthConstant; positivity

private theorem integrable_envelope (Y : ℝ) (j : ℕ) :
    IntegrableOn (tiltEnvelope Y j) (Ici 0) :=
  (((integrable_gamma_tilt j (r := -649/100) (by norm_num [momentRate])).const_mul _).add
      ((integrable_gamma_tilt j (r := 551/100) (by norm_num [momentRate])).const_mul _)).const_mul _

private theorem envelope_nonneg (Y : ℝ) (j : ℕ) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ tiltEnvelope Y j t := by
  unfold tiltEnvelope
  have := gammaWeight_nonneg j ht
  have := growth_nonneg
  positivity

private theorem integral_envelope_le {Y T : ℝ} (hY : 0 ≤ Y) (hT : T ∈ Icc ((6/5)*Y) ((61/50)*Y)) :
    (∫ t in Ici (0 : ℝ), tiltEnvelope Y ⌊momentRate*T⌋₊ t) ≤
      rampGrowthConstant * (1+3150/2599) * Real.exp (-Y/100) := by
  let j := ⌊momentRate*T⌋₊
  have hL := integrable_gamma_tilt j (r := -649/100) (by norm_num [momentRate])
  have hU := integrable_gamma_tilt j (r := 551/100) (by norm_num [momentRate])
  unfold tiltEnvelope
  rw [integral_const_mul, integral_add (hL.const_mul _) (hU.const_mul _),
    integral_const_mul, integral_const_mul, integral_gamma_tilt _ (by norm_num [momentRate]),
    integral_gamma_tilt _ (by norm_num [momentRate])]
  rw [show momentRate / (momentRate - -649 / 100) = (3150/3799 : ℝ) by norm_num [momentRate],
    show momentRate / (momentRate - 551 / 100) = (3150/2599 : ℝ) by norm_num [momentRate], mul_assoc]
  apply mul_le_mul_of_nonneg_left _ growth_nonneg
  have h₀ := lower_gamma_tilt_bound hY hT.1
  have h₁ := upper_gamma_tilt_bound hY (by linarith [hT.1]) hT.2
  linarith

private theorem outside_bound {Y t : ℝ} (j : ℕ) (ht : 0 ≤ t) (hout : t ∉ Icc Y (3*Y/2)) :
    |normalizedRamp t| * gammaWeight j t ≤ tiltEnvelope Y j t := by
  have hw := gammaWeight_nonneg j ht
  have hbase := mul_le_mul_of_nonneg_right (normalizedRamp_tilt_bound ht) hw
  rw [mul_right_comm] at hbase
  apply hbase.trans
  unfold tiltEnvelope
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ growth_nonneg
  by_cases h : t < Y
  · apply le_add_of_le_of_nonneg _ (by positivity)
    rw [mul_left_comm (Real.exp _) (gammaWeight j t), ← Real.exp_add]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hw
  · have hh : 3*Y/2 < t := lt_of_not_ge (fun he => hout ⟨le_of_not_gt h, he⟩)
    apply le_add_of_nonneg_of_le (by positivity)
    rw [mul_left_comm (Real.exp _) (gammaWeight j t), ← Real.exp_add]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hw

theorem integrable_weighted_abs (j : ℕ) : IntegrableOn
    (fun t => |normalizedRamp t| * gammaWeight j t) (Ici 0) := by
  have hm : Measurable (fun t => |normalizedRamp t| * gammaWeight j t) :=
    ((continuous_abs.measurable.comp measurable_normalizedRamp).mul
      (Continuous.measurable (by unfold gammaWeight; fun_prop)))
  apply ((integrable_gamma_tilt j (r := 51/100) (by norm_num [momentRate])).const_mul
    rampGrowthConstant).mono' hm.aestronglyMeasurable
  filter_upwards [ae_restrict_mem (measurableSet_Ici : MeasurableSet (Ici (0 : ℝ)))] with t ht
  have hw := gammaWeight_nonneg j ht
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) hw)]
  exact (mul_le_mul_of_nonneg_right (normalizedRamp_tilt_bound ht) hw).trans_eq (by ring)

/-- The discarded weighted mass in Log 55 (4) is exponentially small, with
absolute rate 1/100 and the same constant throughout the interior window. -/
theorem gamma_discarded_bound {Y T : ℝ} (hY : 0 ≤ Y) (hT : T ∈ Icc ((6/5)*Y) ((61/50)*Y)) :
    (∫ t in Ici (0 : ℝ) \ Icc Y (3*Y/2), |normalizedRamp t| * gammaWeight ⌊momentRate*T⌋₊ t) ≤
      rampGrowthConstant * (1+3150/2599) * Real.exp (-Y/100) := by
  let j := ⌊momentRate*T⌋₊
  let S := Ici (0 : ℝ) \ Icc Y (3*Y/2)
  have hsub : S ⊆ Ici 0 := diff_subset
  have hb : (∫ t in S, |normalizedRamp t| * gammaWeight j t) ≤ ∫ t in S, tiltEnvelope Y j t :=
    setIntegral_mono_on ((integrable_weighted_abs j).mono_set hsub)
      ((integrable_envelope Y j).mono_set hsub) (measurableSet_Ici.diff measurableSet_Icc)
      (fun t ht => outside_bound j ht.1 ht.2)
  apply hb.trans
  apply le_trans _ (integral_envelope_le hY hT)
  exact setIntegral_mono_set (integrable_envelope Y j)
    (ae_restrict_mem measurableSet_Ici |>.mono fun t ht => envelope_nonneg Y j ht) (ae_of_all _ hsub)

/-- The signed moment and the one-sided prime-window estimate control the
full gamma-weighted absolute mass, uniformly in the location of the center. -/
theorem gamma_absolute_window {M Y T η : ℝ} (hY : 0 ≤ Y) (hη : 0 ≤ η)
    (hT : T ∈ Icc ((6/5)*Y) ((61/50)*Y))
    (hbound : ∀ t ∈ Icc Y (3*Y/2), normalizedRamp t ≤ Real.exp (η*t))
    (hsign : ∀ j : ℕ, |signedRampMoment j| ≤ M) :
    (∫ t in Ici (0 : ℝ), |normalizedRamp t| * gammaWeight ⌊momentRate*T⌋₊ t) ≤
      2 * Real.exp (η*(3*Y/2)) + 2*rampGrowthConstant*(1+3150/2599) * Real.exp (-Y/100) + M := by
  let j := ⌊momentRate*T⌋₊
  let A := Real.exp (η*(3*Y/2))
  let g := fun t => normalizedRamp t * gammaWeight j t
  have hwI : IntegrableOn (gammaWeight j) (Ici 0) := by
    simpa using integrable_gamma_tilt j (r := 0) (by norm_num [momentRate])
  have hg : IntegrableOn g (Ici 0) := by
    apply (integrable_weighted_abs j).mono' ((measurable_normalizedRamp.mul
      (Continuous.measurable (show Continuous (gammaWeight j) by unfold gammaWeight; fun_prop))).aestronglyMeasurable)
    filter_upwards [ae_restrict_mem (measurableSet_Ici : MeasurableSet (Ici (0 : ℝ)))] with t ht
    change |normalizedRamp t * gammaWeight j t| ≤ |normalizedRamp t| * gammaWeight j t
    simp only [abs_mul, abs_of_nonneg (gammaWeight_nonneg j ht), le_refl]
  have ha : IntegrableOn (fun t => max (g t) 0) (Ici 0) := hg.sup (integrable_zero _ _ _)
  have hpos : (∫ t in Ici (0 : ℝ), max (g t) 0) ≤ A + rampGrowthConstant*(1+3150/2599)*Real.exp (-Y/100) := by
    have hb := integral_mono_ae ha ((hwI.const_mul A).add (integrable_envelope Y j)) (by
      filter_upwards [ae_restrict_mem (measurableSet_Ici : MeasurableSet (Ici (0 : ℝ)))] with t ht
      change max (normalizedRamp t * gammaWeight j t) 0 ≤ A*gammaWeight j t + tiltEnvelope Y j t
      have hw := gammaWeight_nonneg j ht
      have he := envelope_nonneg Y j ht
      have hA : 0 ≤ A := (Real.exp_pos _).le
      apply max_le _ (add_nonneg (mul_nonneg hA hw) he)
      by_cases h : t ∈ Icc Y (3*Y/2)
      · apply le_add_of_le_of_nonneg _ he
        exact mul_le_mul_of_nonneg_right
          ((hbound t h).trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h.2 hη))) hw
      · exact le_add_of_nonneg_of_le (mul_nonneg hA hw)
          ((mul_le_mul_of_nonneg_right (le_abs_self _) hw).trans (outside_bound j ht h)))
    simp only [Pi.add_apply] at hb
    rw [integral_add (hwI.const_mul A) (integrable_envelope Y j), integral_const_mul, integral_gammaWeight, mul_one] at hb
    exact hb.trans (add_le_add_right (integral_envelope_le hY hT) A)
  have hx := absolute_mass_of_signed_moment (volume.restrict (Ici (0 : ℝ))) g hg ha hpos
    (show -M ≤ ∫ t in Ici (0 : ℝ), g t from (abs_le.mp (hsign j)).1)
  have he : (∫ t in Ici (0 : ℝ), |g t|) = ∫ t in Ici (0 : ℝ), |normalizedRamp t| * gammaWeight j t :=
    setIntegral_congr_fun measurableSet_Ici fun t ht => by
      simp only [g, abs_mul, abs_of_nonneg (gammaWeight_nonneg j ht)]
  rw [he] at hx
  dsimp only [A] at hx
  linarith

end HilbertPolya.Weil
