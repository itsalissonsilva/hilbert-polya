import HilbertPolya.ThetaMoment
import HilbertPolya.EntireTransforms
import HilbertPolya.FiniteCutoff
import HilbertPolya.PrimeContinuity
import HilbertPolya.GlobalCorrelation
import HilbertPolya.PrimeOperator
import Mathlib.MeasureTheory.Integral.Prod

/-! Sufficient signed, real-variable estimates for Log 55's cutoff transfer. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology

namespace HilbertPolya.Weil.CutoffEstimate

/-- The positive-side part of the arithmetic identity $k*B=0$. -/
def ReflectedCausal (f : tests) : Prop := ∀ t : ℝ, 0 ≤ t →
  causalKernel f t = -(∫ u in Set.Ici (0 : ℝ), theta (t + u) * primeCorrelation f (-u))

/-- Exponential decay of the causal tail follows from the signed null
identity and a coarse symmetric growth bound for the prime correlation. -/
theorem causal_integrable_of_reflection (f : tests) (hnull : ReflectedCausal f)
    {C : ℝ} (hC : 0 ≤ C) (hg : ∀ u : ℝ, |primeCorrelation f u| ≤ C * Real.exp (2 * |u|)) :
    IntegrableOn (fun t => |causalKernel f t|) (Set.Ici 0) := by
  obtain ⟨A, hA, hθ⟩ := theta_exp_bound 3
  have hhalf : IntegrableOn (fun t : ℝ => Real.exp (-t)) (Set.Ici 0) :=
    Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi (integrableOn_exp_neg_Ioi 0)
  have hb : Measurable (primeCorrelation f) :=
    (Complex.continuous_re.comp (continuous_mixed_translate f f)).measurable
  have hm : Measurable (causalKernel f) := by
    have hprod : Measurable (fun p : ℝ × ℝ => theta (p.1 - p.2) * primeCorrelation f p.2) :=
      (measurable_theta.comp (measurable_fst.sub measurable_snd)).mul (hb.comp measurable_snd)
    exact (hprod.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Set.Ici 0))).measurable
  apply (hhalf.const_mul (A * C)).mono' (by
    simpa only [Real.norm_eq_abs] using hm.norm.aestronglyMeasurable)
  filter_upwards [ae_restrict_mem (measurableSet_Ici : MeasurableSet (Set.Ici (0 : ℝ)))] with t ht
  have ht' : 0 ≤ t := ht
  simp only [Real.norm_eq_abs, abs_abs, hnull t ht', abs_neg]
  have hbound : ∀ᵐ u ∂volume.restrict (Set.Ici (0 : ℝ)),
      ‖theta (t+u) * primeCorrelation f (-u)‖ ≤ (A*C*Real.exp (-t)) * Real.exp (-u) := by
    filter_upwards [ae_restrict_mem (measurableSet_Ici : MeasurableSet (Set.Ici (0 : ℝ)))] with u hu
    have hu' : 0 ≤ u := hu
    have h1 := hθ (t + u)
    have h2 := hg (-u)
    rw [abs_of_nonneg (add_nonneg ht' hu')] at h1
    rw [abs_neg, abs_of_nonneg hu'] at h2
    rw [Real.norm_eq_abs, abs_mul]
    calc
      _ ≤ (A * Real.exp (-(3 * (t + u)))) * (C * Real.exp (2 * u)) :=
        mul_le_mul h1 h2 (abs_nonneg _) (mul_nonneg hA (Real.exp_pos _).le)
      _ = (A*C) * Real.exp (-(3*(t+u)) + 2*u) := by rw [Real.exp_add]; ring
      _ ≤ (A*C) * Real.exp (-t + -u) := mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (by linarith)) (mul_nonneg hA hC)
      _ = _ := by rw [Real.exp_add]; ring
  have hh := norm_integral_le_of_norm_le (hhalf.const_mul (A*C*Real.exp (-t))) hbound
  have hunit : (∫ u in Set.Ici (0 : ℝ), Real.exp (-u)) = 1 := by
    rw [integral_Ici_eq_integral_Ioi, integral_exp_neg_Ioi_zero]
  rw [integral_const_mul, hunit, mul_one, Real.norm_eq_abs] at hh
  exact hh

/-- Data before taking the analytic cutoff limit. The same signed identity
holds at all cutoffs, and the same entire correction works for each test. -/
structure SignedWindowData (f : tests) where
  correction : ℂ → ℂ
  entire : Differentiable ℂ correction
  reflected : ReflectedCausal f
  crossing (U : ℝ) (hU : 0 ≤ U) (z : ℂ) :
    (centeredXi * primeCutoff f U) z - (multiplier f.val * deriv centeredXi + centeredXi * correction) z =
      (∫ p in quadrant, crossings f U z p) - ∫ t in Set.Ici 0, discarded f U z t
  windows (ε : ℝ) (hε : 0 < ε) : ∃ (C : ℝ) (U : ℕ → ℝ),
    (∀ n, 0 ≤ U n) ∧ Tendsto U atTop atTop ∧
    ∀ n, ∀ u ∈ Set.Icc (120/121*U n) (122/121*U n), |primeCorrelation f u| ≤ C * Real.exp (ε*u)

theorem primeCutoffTransfer_of_signed_windows (h : ∀ f : tests, Nonempty (SignedWindowData f)) :
    PrimeCutoffTransfer := by
  intro f
  obtain ⟨d⟩ := h f
  obtain ⟨C₀, hC₀, coarse⟩ := exists_primeCorrelation_global f
  refine ⟨d.correction, d.entire, ?_⟩
  intro w hw
  let δ := w.re / 2
  let b := w.re + δ
  have hδ : 0 < δ := half_pos hw
  obtain ⟨M, U, hU, htop, hwin⟩ := d.windows (δ/4) (by positivity)
  let D := Metric.ball w δ
  have hstrip (z : ℂ) (hz : z ∈ D) : δ ≤ z.re ∧ z.re ≤ b := by
    have hdist : ‖z - w‖ < δ := by simpa [D, Metric.mem_ball, dist_eq_norm] using hz
    have hd : |(z - w).re| < δ := (Complex.abs_re_le_norm _).trans_lt hdist
    rw [Complex.sub_re, abs_lt] at hd
    dsimp [δ, b] at *
    constructor <;> linarith
  let C := max C₀ M
  have hglob (u : ℝ) (hu : 0 ≤ u) : |primeCorrelation f u| ≤ C * Real.exp (2*u) := by
    simpa [abs_of_nonneg hu] using (coarse u).trans
      (mul_le_mul_of_nonneg_right (le_max_left C₀ M) (Real.exp_pos _).le)
  have hlocal (n : ℕ) (u : ℝ) (hu : u ∈ Set.Icc (120/121*U n) (122/121*U n)) :
      |primeCorrelation f u| ≤ C * Real.exp (δ/4*u) := (hwin n u hu).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)
  refine ⟨(differentiable_test_multiplier f).analyticAt w, D, U, Metric.isOpen_ball,
    Metric.mem_ball_self hδ, fun z hz => hδ.trans_le (hstrip z hz).1, htop, ?_, ?_⟩
  · exact fun n => differentiable_primeCutoff f (U n)
  · exact (converges f d.correction D U hδ hstrip (hC₀.trans (le_max_left _ _))
      hU htop hglob hlocal (integrableOn_momentDensity b)
      (causal_integrable_of_reflection f d.reflected hC₀ coarse)
      (fun n z _ => d.crossing (U n) (hU n) z)).2

end HilbertPolya.Weil.CutoffEstimate

namespace HilbertPolya.Weil

/-- The prime generator from the signed boundary identity and good windows
for each test, together with the classical residue formula. -/
theorem prime_dilation_of_signed_windows
    (h : ∀ f : tests, Nonempty (CutoffEstimate.SignedWindowData f)) (hef : MixedExplicitFormula) :
    let hc := CutoffEstimate.primeCutoffTransfer_of_signed_windows h
    let hw := windowTransfer_of_primeCutoff hc
    letI : FormLaws := formLaws_of_archIntegrable (archIntegrable_of_windowTransfer hw hef)
    letI : Fact Positive := ⟨positive_of_windowTransfer hw hef⟩
    IsSelfAdjoint generator ∧ {z : ℂ | IsNontrivialZetaZero z} =
      (fun z : ℂ => 1 / 2 + Complex.I * z) '' partialSpectrum generator :=
  prime_dilation_spectral_theorem (CutoffEstimate.primeCutoffTransfer_of_signed_windows h) hef

end HilbertPolya.Weil
