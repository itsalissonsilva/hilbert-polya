import HilbertPolya.CrossingCriterion
import HilbertPolya.PoleMoments
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

noncomputable section
open Filter MeasureTheory Set Complex
open scoped Topology
namespace HilbertPolya.Weil.CutoffEstimate

theorem theta_even (t : ℝ) : theta (-t) = theta t := by simp [theta]

theorem integrable_exp_neg_abs : Integrable (fun t : ℝ => Real.exp (-|t|)) := by
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ)), integrableOn_union]
  constructor
  · apply (integrableOn_exp_Iic 0).congr_fun _ measurableSet_Iic
    intro t ht
    simp only [abs_of_nonpos (show t ≤ 0 from ht), neg_neg]
  · apply (integrableOn_exp_neg_Ioi 0).congr_fun _ measurableSet_Ioi
    intro t ht
    simp only [abs_of_pos (show 0 < t from ht)]

theorem measurable_primeCorrelation (f : tests) : Measurable (primeCorrelation f) :=
  (Complex.continuous_re.comp (continuous_mixed_translate f f)).measurable

theorem measurable_causalKernel (f : tests) : Measurable (causalKernel f) := by
  have hm : Measurable (fun p : ℝ × ℝ => theta (p.1-p.2) * primeCorrelation f p.2) :=
    (measurable_theta.comp (measurable_fst.sub measurable_snd)).mul
      ((measurable_primeCorrelation f).comp measurable_snd)
  exact (hm.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ici 0))).measurable

/-- Absolute convergence of the full two-sided theta convolution at each time. -/
theorem integrable_theta_primeCorrelation (f : tests) (t : ℝ) :
    Integrable (fun u => theta (t-u) * primeCorrelation f u) := by
  obtain ⟨A, hA, ha⟩ := theta_exp_bound 2
  obtain ⟨C, hC, hc⟩ := exists_primeCorrelation_exp_abs f
  have hm : Measurable (fun u => theta (t-u) * primeCorrelation f u) :=
    (measurable_theta.comp (measurable_const.sub measurable_id)).mul
    (measurable_primeCorrelation f)
  apply (integrable_exp_neg_abs.const_mul (A*C*Real.exp (2*|t|))).mono' hm.aestronglyMeasurable
  filter_upwards with u
  have htri : |u| ≤ |t| + |t-u| := by
    simpa only [sub_sub_cancel] using abs_sub t (t-u)
  rw [Real.norm_eq_abs, abs_mul]
  calc
    _ ≤ A * Real.exp (-(2 * |t-u|)) * (C * Real.exp |u|) :=
      mul_le_mul (ha _) (hc u) (abs_nonneg _) (mul_nonneg hA (Real.exp_pos _).le)
    _ = A * C * Real.exp (-(2 * |t-u|) + |u|) := by rw [Real.exp_add]; ring
    _ ≤ A * C * Real.exp (2*|t| + -|u|) := by
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (mul_nonneg hA hC)
    _ = _ := by rw [Real.exp_add]; ring

/-- Half-line reflection is obtained by splitting the full arithmetic null
convolution. Absolute convergence holds without a nullity hypothesis. -/
theorem reflected_of_theta_null (f : tests)
    (h : ∀ t : ℝ, 0 ≤ t → (∫ u : ℝ, theta (t-u) * primeCorrelation f u) = 0) :
    ReflectedCausal f := by
  intro t ht
  let F := fun u : ℝ => theta (t-u) * primeCorrelation f u
  have hI : Integrable F := integrable_theta_primeCorrelation f t
  have hs := intervalIntegral.integral_Iic_add_Ioi (b := (0 : ℝ)) hI.integrableOn hI.integrableOn
  have hr : (∫ u in Ici (0 : ℝ), theta (t+u) * primeCorrelation f (-u)) = ∫ u in Iic 0, F u := by
    rw [integral_Ici_eq_integral_Ioi]
    simpa only [F, sub_neg_eq_add, neg_zero] using integral_comp_neg_Ioi 0 F
  rw [hr, causalKernel, integral_Ici_eq_integral_Ioi]
  change (∫ u in Ioi (0 : ℝ), F u) = _
  rw [show (∫ u, F u) = 0 from h t ht] at hs
  linarith

/-- The causal kernel decays at every exponential rate on both sides.
For negative time this follows from the original positive half-line
integral. The sign in the reflected identity gives the other side. -/
theorem causal_exp_bound (f : tests) (href : ReflectedCausal f) (c : ℝ) :
    ∃ K ≥ (0 : ℝ), ∀ t : ℝ, |causalKernel f t| ≤ K * Real.exp (-(c * |t|)) := by
  let d := max c 2
  obtain ⟨A,hA,hθ⟩ := theta_exp_bound d
  obtain ⟨C,hC,hB⟩ := exists_primeCorrelation_exp_abs f
  have hhalf : IntegrableOn (fun u : ℝ => Real.exp (-u)) (Ici 0) :=
    Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi (integrableOn_exp_neg_Ioi 0)
  have hunit : (∫ u in Ici (0 : ℝ), Real.exp (-u)) = 1 := by
    rw [integral_Ici_eq_integral_Ioi, integral_exp_neg_Ioi_zero]
  have hside (a : ℝ) (ha : 0 ≤ a) (g : ℝ → ℝ)
      (hg : ∀ u : ℝ, 0 ≤ u → |g u| ≤ C * Real.exp u) :
      |∫ u in Ici (0 : ℝ), theta (a+u) * g u| ≤ (A*C) * Real.exp (-(c*a)) := by
    have hnorm : ∀ᵐ u ∂volume.restrict (Ici (0 : ℝ)),
        ‖theta (a+u) * g u‖ ≤ (A*C*Real.exp (-(c*a))) * Real.exp (-u) := by
      filter_upwards [ae_restrict_mem measurableSet_Ici] with u hu
      have hu' : 0 ≤ u := hu
      have h1 := hθ (a + u)
      rw [abs_of_nonneg (add_nonneg ha hu')] at h1
      rw [Real.norm_eq_abs, abs_mul]
      calc
        _ ≤ A * Real.exp (-(d*(a+u))) * (C*Real.exp u) :=
          mul_le_mul h1 (hg u hu') (abs_nonneg _) (mul_nonneg hA (Real.exp_pos _).le)
        _ = (A*C) * Real.exp (-(d*(a+u))+u) := by rw [Real.exp_add]; ring
        _ ≤ (A*C) * Real.exp (-(c*a)+ -u) := by
          apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (mul_nonneg hA hC)
          nlinarith [mul_nonneg (sub_nonneg.mpr (le_max_left c 2)) ha,
            mul_nonneg (sub_nonneg.mpr (le_max_right c 2)) hu']
        _ = _ := by rw [Real.exp_add]; ring
    have hh := norm_integral_le_of_norm_le (hhalf.const_mul (A*C*Real.exp (-(c*a)))) hnorm
    simpa only [Real.norm_eq_abs, integral_const_mul, hunit, mul_one] using hh
  refine ⟨A*C, mul_nonneg hA hC, fun t => ?_⟩
  by_cases ht : 0 ≤ t
  · rw [href t ht, abs_neg, abs_of_nonneg ht]
    exact hside t ht (fun u => primeCorrelation f (-u)) (fun u hu => by
      simpa [abs_of_nonneg hu] using hB (-u))
  · rw [abs_of_nonpos (le_of_not_ge ht), causalKernel]
    have he (u : ℝ) : theta (t-u) = theta (-t+u) := by
      rw [show t-u = -(-t+u) by ring, theta_even]
    simp_rw [he]
    exact hside (-t) (by linarith) (primeCorrelation f) (fun u hu => by
      simpa [abs_of_nonneg hu] using hB u)

end HilbertPolya.Weil.CutoffEstimate
