import HilbertPolya.CutoffEstimate
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Normed.Group.FunctionSeries

/-! Global decay and exponential moments for the exact arithmetic theta series. -/

noncomputable section
open Filter MeasureTheory

namespace HilbertPolya.Weil.CutoffEstimate

private def term (m : ℕ) (s : ℝ) :=
  let y := Real.pi * ((m : ℝ) + 1)^2 * Real.exp (2*s)
  Real.exp (s/2) * (4*y^2 - 6*y) * Real.exp (-y)

private theorem term_bound (m : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    0 ≤ term m s ∧ term m s ≤ (64 * Real.exp (s/2 - s^2)) * Real.exp (-(m : ℝ)) := by
  let a := Real.pi * ((m : ℝ) + 1)^2
  let y := a * Real.exp (2*s)
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have ha : 3 * ((m : ℝ)+1)^2 ≤ a :=
    mul_le_mul_of_nonneg_right Real.pi_gt_three.le (sq_nonneg _)
  have ha3 : 3 ≤ a := by nlinarith [sq_nonneg (m : ℝ)]
  have ha6 : 6 * (m : ℝ) ≤ a := by nlinarith [sq_nonneg (m : ℝ)]
  have hay : a ≤ y := by
    exact le_mul_of_one_le_right (by linarith) (Real.one_le_exp (by linarith))
  have hst : s ≤ Real.exp s := by linarith [Real.add_one_le_exp s]
  have hs2 : s^2 ≤ Real.exp (2*s) := by
    rw [two_mul, Real.exp_add, ← sq]
    exact pow_le_pow_left₀ hs hst 2
  have hsy : 3 * s^2 ≤ y := mul_le_mul ha3 hs2 (sq_nonneg _) (by linarith)
  have hexp : -y / 2 ≤ -(m : ℝ) - s^2 := by linarith
  have hy : 3 ≤ y := ha3.trans hay
  have hp : 0 ≤ 4*y^2 - 6*y := by nlinarith [mul_nonneg (by linarith : 0 ≤ y) (by linarith : 0 ≤ 4*y-6)]
  have h4 : y/4 ≤ Real.exp (y/4) := by linarith [Real.add_one_le_exp (y/4)]
  have hpoly : 4*y^2 - 6*y ≤ 64 * Real.exp (y/2) := by
    have hh := pow_le_pow_left₀ (by linarith : 0 ≤ y/4) h4 2
    rw [show y/2 = y/4 + y/4 by ring, Real.exp_add]
    nlinarith
  change 0 ≤ Real.exp (s/2) * (4*y^2 - 6*y) * Real.exp (-y) ∧ _
  refine ⟨by positivity, ?_⟩
  change Real.exp (s/2) * (4*y^2 - 6*y) * Real.exp (-y) ≤ _
  calc
    _ ≤ Real.exp (s/2) * (64 * Real.exp (y/2)) * Real.exp (-y) := by gcongr
    _ = 64 * Real.exp (s/2 - y/2) := by
      rw [show s/2 - y/2 = s/2 + y/2 + -y by ring, Real.exp_add, Real.exp_add]
      ring
    _ ≤ 64 * Real.exp (s/2 - s^2 + -(m : ℝ)) := by
      gcongr
      linarith
    _ = _ := by rw [Real.exp_add]; ring

/-- Pointwise domination for differentiating the theta primitive term by term. -/
theorem thetaSummand_bound (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    let y := Real.pi * ((n : ℝ) + 1)^2 * Real.exp (2*t)
    let q := Real.exp (t/2) * (4*y^2 - 6*y) * Real.exp (-y)
    0 ≤ q ∧ q ≤ (64 * Real.exp (t/2 - t^2)) * Real.exp (-(n : ℝ)) :=
  term_bound n ht

/-- The arithmetic series is bounded by an explicit summable geometric mass
times a Gaussian in log coordinates. -/
theorem theta_gaussian_bound (t : ℝ) :
    |theta t| ≤ (64 * ∑' m : ℕ, Real.exp (-(m : ℝ))) * Real.exp (|t|/2 - |t|^2) := by
  let C := 64 * Real.exp (|t|/2 - |t|^2)
  have hdom : Summable (fun m : ℕ => C * Real.exp (-(m : ℝ))) :=
    Real.summable_exp_neg_nat.mul_left C
  have hsum : Summable (fun m => term m |t|) :=
    hdom.of_nonneg_of_le (fun m => (term_bound m (abs_nonneg t)).1)
      (fun m => (term_bound m (abs_nonneg t)).2)
  change |∑' m, term m (abs t)| ≤ _
  rw [abs_of_nonneg (tsum_nonneg (fun m => (term_bound m (abs_nonneg t)).1))]
  calc
    _ ≤ ∑' m : ℕ, C * Real.exp (-(m : ℝ)) :=
      hsum.tsum_le_tsum (fun m => (term_bound m (abs_nonneg t)).2) hdom
    _ = _ := by rw [tsum_mul_left]; dsimp [C]; ring

theorem theta_exp_bound (c : ℝ) :
    ∃ A ≥ (0 : ℝ), ∀ t : ℝ, |theta t| ≤ A * Real.exp (-(c * |t|)) := by
  let K := 64 * ∑' m : ℕ, Real.exp (-(m : ℝ))
  have hK : 0 ≤ K := mul_nonneg (by norm_num) (tsum_nonneg fun _ => (Real.exp_pos _).le)
  let B := ((c + 1/2) / 2)^2
  refine ⟨K * Real.exp B, mul_nonneg hK (Real.exp_pos _).le, fun t => ?_⟩
  calc
    _ ≤ K * Real.exp (|t|/2 - |t|^2) := theta_gaussian_bound t
    _ ≤ K * Real.exp (B + -(c * |t|)) := by
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hK
      dsimp [B]
      nlinarith [sq_nonneg (|t| - (c + 1/2)/2)]
    _ = _ := by simp only [Real.exp_add]; ring

theorem measurable_theta : Measurable theta := by
  change Measurable (fun t : ℝ => ∑' m, term m |t|)
  apply Measurable.tsum
  intro m
  unfold term
  fun_prop

theorem continuous_theta : Continuous theta := by
  change Continuous (fun t : ℝ => ∑' m, term m |t|)
  apply continuous_tsum (u := fun m : ℕ => (64*Real.exp 1) * Real.exp (-(m : ℝ)))
  · intro m
    unfold term
    fun_prop
  · exact Real.summable_exp_neg_nat.mul_left _
  · intro m t
    have hb := term_bound m (abs_nonneg t)
    rw [Real.norm_eq_abs, abs_of_nonneg hb.1]
    apply hb.2.trans
    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 64)
    exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (|t| - 1/4)])

/-- Every exponential moment used in the crossing estimate is integrable,
including its fixed coefficient 502 in the second coordinate. -/
theorem integrableOn_momentDensity (b : ℝ) : IntegrableOn (momentDensity b) quadrant := by
  let c := max b 502 + 1
  obtain ⟨A, hA, hdecay⟩ := theta_exp_bound c
  have hhalf : IntegrableOn (fun t : ℝ => Real.exp (-t)) (Set.Ici 0) :=
    Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi (integrableOn_exp_neg_Ioi 0)
  have hprod : IntegrableOn (fun p : ℝ × ℝ => Real.exp (-p.1) * Real.exp (-p.2)) quadrant := by
    rw [IntegrableOn, quadrant, Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact hhalf.mul_prod hhalf
  have hm : Measurable (momentDensity b) :=
    (continuous_abs.measurable.comp (measurable_theta.comp (measurable_fst.add measurable_snd))).mul
      (by fun_prop)
  apply (hprod.const_mul A).mono' hm.aestronglyMeasurable
  filter_upwards [ae_restrict_mem (measurableSet_Ici.prod measurableSet_Ici : MeasurableSet quadrant)] with p hp
  obtain ⟨hr, hs⟩ : 0 ≤ p.1 ∧ 0 ≤ p.2 := hp
  have hbd := hdecay (p.1 + p.2)
  rw [abs_of_nonneg (add_nonneg hr hs)] at hbd
  have hcr : b + 1 ≤ c := by dsimp [c]; linarith [le_max_left b (502 : ℝ)]
  have hcs : 502 + 1 ≤ c := by dsimp [c]; linarith [le_max_right b (502 : ℝ)]
  rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ momentDensity b p by unfold momentDensity; positivity)]
  calc
    _ ≤ (A * Real.exp (-(c*(p.1+p.2)))) * Real.exp (b*p.1+502*p.2) :=
      mul_le_mul_of_nonneg_right hbd (Real.exp_pos _).le
    _ = A * Real.exp (-(c*(p.1+p.2)) + (b*p.1+502*p.2)) := by simp only [Real.exp_add]; ring
    _ ≤ A * Real.exp (-p.1 + -p.2) := by
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hA
      nlinarith [mul_nonneg (sub_nonneg.mpr hcr) hr, mul_nonneg (sub_nonneg.mpr hcs) hs]
    _ = _ := by rw [Real.exp_add]

end HilbertPolya.Weil.CutoffEstimate
