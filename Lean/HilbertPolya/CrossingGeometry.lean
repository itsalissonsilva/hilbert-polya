import HilbertPolya.CausalTransform
import Mathlib.Analysis.Convolution

noncomputable section
open MeasureTheory Filter Set Complex
namespace HilbertPolya.Weil.CutoffEstimate

private def plane (f : tests) (z : ℂ) (t u : ℝ) : ℂ :=
  (theta (t-u) : ℂ) * sample f z u t

private def headSlice (f : tests) (U : ℝ) (z : ℂ) (t : ℝ) : ℂ :=
  ∫ u in Icc (0 : ℝ) U, plane f z t u

private def tailSlice (f : tests) (U : ℝ) (z : ℂ) (t : ℝ) : ℂ :=
  ∫ u in Ici U, plane f z t u

private theorem plane_eq (f : tests) (z : ℂ) (t u : ℝ) : plane f z t u =
    ((theta (t-u) * primeCorrelation f u : ℝ) : ℂ) * exp (-z*t) := by
  simp [plane, sample, mul_assoc]

private theorem integrable_plane (f : tests) (z : ℂ) (t : ℝ) : Integrable (plane f z t) := by
  simp_rw [funext (plane_eq f z t)]
  exact (integrable_theta_primeCorrelation f t).ofReal.mul_const _

private theorem tail_eq (f : tests) {U : ℝ} (hU : 0 ≤ U) (z : ℂ) (t : ℝ) :
    tailSlice f U z t = weighted (causalKernel f) z t - headSlice f U z t := by
  have hI := integrable_plane f z t
  have hsum := intervalIntegral.integral_Ici_sub_Ici' (a := (0 : ℝ)) (b := U) hI.integrableOn hI.integrableOn
  rw [intervalIntegral.integral_of_le hU, ← integral_Icc_eq_integral_Ioc] at hsum
  have he : (∫ u in Ici (0 : ℝ), plane f z t u) = weighted (causalKernel f) z t := by
    change _ = ((∫ u in Ici (0 : ℝ), theta (t-u) * primeCorrelation f u : ℝ) : ℂ) * exp (-z*t)
    have hc : ((∫ u in Ici (0 : ℝ), theta (t-u) * primeCorrelation f u : ℝ) : ℂ) =
        ∫ u in Ici (0 : ℝ), ((theta (t-u) * primeCorrelation f u : ℝ) : ℂ) :=
      integral_complex_ofReal.symm
    rw [hc, ← integral_mul_const]
    exact integral_congr_ae (ae_of_all _ (plane_eq f z t))
  rw [he] at hsum
  change _ = _ - ∫ u in Icc (0 : ℝ) U, plane f z t u
  rw [← hsum]
  simp [tailSlice]

/-- Integrating the head in the opposite order factors the full weighted
convolution. The second factor is the cutoff of the actual prime correlation. -/
private theorem head_fubini (f : tests) {U : ℝ} (hU : 0 ≤ U) (z : ℂ) :
    Integrable (headSlice f U z) ∧
    (∫ t, headSlice f U z t) = thetaTransform z * primeCutoff f U z := by
  let h := (Icc (0 : ℝ) U).indicator (weighted (primeCorrelation f) z)
  have hC : Continuous (primeCorrelation f) := Complex.continuous_re.comp (continuous_mixed_translate f f)
  have hI : Integrable h := (show Continuous (weighted (primeCorrelation f) z) by
    unfold weighted; fun_prop).continuousOn.integrableOn_compact isCompact_Icc |>.integrable_indicator measurableSet_Icc
  have hθ := integrable_weighted measurable_theta theta_exp_bound z
  have hconv : headSlice f U z = convolution h (weighted theta z) (ContinuousLinearMap.mul ℂ ℂ) volume := by
    funext t
    change (∫ u in Icc (0 : ℝ) U, plane f z t u) = ∫ u, h u * weighted theta z (t-u)
    rw [← integral_indicator measurableSet_Icc]
    apply integral_congr_ae
    filter_upwards with u
    by_cases hu : u ∈ Icc (0 : ℝ) U
    · simp only [h, Set.indicator_of_mem hu, weighted, plane, sample, Complex.ofReal_sub]
      have he : exp (-z*(t : ℂ)) = exp (-z*(u : ℂ)) * exp (-z*((t : ℂ)-u)) := by
        rw [← Complex.exp_add]
        congr 1
        ring
      rw [he]
      ring
    · simp [h, hu]
  rw [hconv]
  refine ⟨hI.integrable_convolution (ContinuousLinearMap.mul ℂ ℂ) hθ, ?_⟩
  rw [integral_convolution _ hI hθ]
  change (∫ u, h u) * thetaTransform z = _
  rw [mul_comm, primeCutoff, intervalIntegral.integral_of_le hU]
  congr 1
  rw [show (∫ u, h u) = ∫ u in Icc (0 : ℝ) U, weighted (primeCorrelation f) z u from
    integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc]
  rfl

private theorem half_plus (G : ℝ → ℂ) (U : ℝ) :
    (∫ r in Ici (0 : ℝ), G (U+r)) = ∫ t in Ici U, G t := by
  rw [← integral_indicator measurableSet_Ici, ← integral_indicator measurableSet_Ici,
    ← integral_add_left_eq_self ((Ici U).indicator G) U (μ := volume)]
  apply integral_congr_ae
  filter_upwards with r
  by_cases hr : 0 ≤ r
  · simp [Set.indicator, hr, show U ≤ U+r by linarith]
  · simp [Set.indicator, hr, show ¬ U ≤ U+r by linarith]

private theorem half_minus (G : ℝ → ℂ) (U : ℝ) :
    (∫ r in Ici (0 : ℝ), G (U-r)) = ∫ t in Iic U, G t := by
  rw [← integral_indicator measurableSet_Ici, ← integral_indicator measurableSet_Iic,
    ← integral_sub_left_eq_self ((Iic U).indicator G) volume U]
  apply integral_congr_ae
  filter_upwards with r
  by_cases hr : 0 ≤ r
  · simp [Set.indicator, hr, show U-r ≤ U by linarith]
  · simp [Set.indicator, hr, show ¬ U-r ≤ U by linarith]

private theorem head_minus (G : ℝ → ℂ) (U : ℝ) :
    (∫ s in Ici (0 : ℝ), if s ≤ U then G (U-s) else 0) = ∫ u in Icc 0 U, G u := by
  rw [← integral_indicator measurableSet_Ici, ← integral_indicator measurableSet_Icc,
    ← integral_sub_left_eq_self ((Icc 0 U).indicator G) volume U]
  apply integral_congr_ae
  filter_upwards with s
  by_cases hs : 0 ≤ s <;> by_cases hU : s ≤ U <;> simp [Set.indicator, hs, hU] <;> grind

private def crossLeft (f : tests) (U : ℝ) (z : ℂ) (p : ℝ × ℝ) :=
  if p.2 ≤ U then plane f z (U+p.1) (U-p.2) else 0
private def crossRight (f : tests) (U : ℝ) (z : ℂ) (p : ℝ × ℝ) :=
  plane f z (U-p.1) (U+p.2)

private theorem crossings_eq_sub (f : tests) (U : ℝ) (z : ℂ) :
    crossings f U z = crossLeft f U z - crossRight f U z := by
  funext p
  simp only [crossings, crossLeft, crossRight, Pi.sub_apply, plane,
    show U+p.1-(U-p.2) = p.1+p.2 by ring,
    show U-p.1-(U+p.2) = -(p.1+p.2) by ring, theta_even]
  split_ifs <;> ring

private theorem crossings_integrable (f : tests) (U : ℝ) (z : ℂ) :
    IntegrableOn (crossLeft f U z) quadrant ∧ IntegrableOn (crossRight f U z) quadrant := by
  obtain ⟨C,hC,hB⟩ := exists_primeCorrelation_exp_abs f
  let A := C * Real.exp ((1+‖z‖)*|U|)
  have hA : 0 ≤ A := mul_nonneg hC (Real.exp_pos _).le
  have hdom := (integrableOn_momentDensity ‖z‖).const_mul A
  have hmθ := measurable_theta
  have hmB := measurable_primeCorrelation f
  have hmL : Measurable (crossLeft f U z) := by
    unfold crossLeft plane sample
    apply Measurable.ite (measurableSet_le measurable_snd measurable_const) _ measurable_const
    fun_prop
  have hmR : Measurable (crossRight f U z) := by unfold crossRight plane sample; fun_prop
  have aux (t u r s : ℝ) (hr : 0 ≤ r) (hs : 0 ≤ s) (ht : |t| ≤ |U|+r)
      (hu : |u| ≤ |U|+s) (hθ : theta (t-u) = theta (r+s)) :
      ‖plane f z t u‖ ≤ A * momentDensity ‖z‖ (r,s) := by
    simp only [plane, sample, norm_mul, Complex.norm_real, Real.norm_eq_abs, hθ]
    have hp := mul_le_mul (hB u) (weight_norm_le z t) (norm_nonneg _) (mul_nonneg hC (Real.exp_pos _).le)
    calc
      _ ≤ |theta (r+s)| * ((C*Real.exp |u|) * Real.exp (‖z‖*|t|)) := mul_le_mul_of_nonneg_left hp (abs_nonneg _)
      _ = (C * |theta (r+s)|) * Real.exp (|u| + ‖z‖*|t|) := by rw [Real.exp_add]; ring
      _ ≤ (C * |theta (r+s)|) * Real.exp (((1+‖z‖)*|U|)+(‖z‖*r+502*s)) := by
        apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (mul_nonneg hC (abs_nonneg _))
        linarith [mul_le_mul_of_nonneg_left ht (norm_nonneg z)]
      _ = _ := by dsimp [A, momentDensity]; rw [Real.exp_add]; ring
  constructor
  · apply hdom.mono' hmL.aestronglyMeasurable
    filter_upwards [ae_restrict_mem (measurableSet_Ici.prod measurableSet_Ici : MeasurableSet quadrant)] with p hp
    obtain ⟨hr,hs⟩ : 0 ≤ p.1 ∧ 0 ≤ p.2 := hp
    unfold crossLeft
    split_ifs
    · apply aux _ _ _ _ hr hs
      · simpa [abs_of_nonneg hr] using abs_add_le U p.1
      · simpa [abs_of_nonneg hs] using abs_sub U p.2
      · congr 1; ring
    · rw [norm_zero]
      exact mul_nonneg hA (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le)
  · apply hdom.mono' hmR.aestronglyMeasurable
    filter_upwards [ae_restrict_mem (measurableSet_Ici.prod measurableSet_Ici : MeasurableSet quadrant)] with p hp
    obtain ⟨hr,hs⟩ : 0 ≤ p.1 ∧ 0 ≤ p.2 := hp
    apply aux _ _ _ _ hr hs
    · simpa [abs_of_nonneg hr] using abs_sub U p.1
    · simpa [abs_of_nonneg hs] using abs_add_le U p.2
    · rw [show U-p.1-(U+p.2) = -(p.1+p.2) by ring, theta_even]

private theorem discarded_eq (f : tests) {U : ℝ} (hU : 0 ≤ U) (z : ℂ) :
    (∫ t in Ici (0 : ℝ), discarded f U z t) = ∫ t in Ioi U, weighted (causalKernel f) z t := by
  rw [← integral_indicator measurableSet_Ici, ← integral_indicator measurableSet_Ioi]
  apply integral_congr_ae
  filter_upwards with t
  by_cases ht : U < t
  · simp [Set.indicator, discarded, weighted, ht, (hU.trans ht.le)]
  · simp [Set.indicator, discarded, ht]

/-- Signed rectangle decomposition for the actual theta series and causal
prime correlation. Every cutoff uses the same entire causal transform. -/
theorem signed_cutoff_geometry (f : tests) (href : ReflectedCausal f)
    {U : ℝ} (hU : 0 ≤ U) (z : ℂ) :
    thetaTransform z * primeCutoff f U z - causalTransform f z =
      (∫ p in quadrant, crossings f U z p) - ∫ t in Ici 0, discarded f U z t := by
  obtain ⟨hL,hR⟩ := crossings_integrable f U z
  obtain ⟨hH,hval⟩ := head_fubini f hU z
  have hK := integrable_weighted (measurable_causalKernel f) (causal_exp_bound f href) z
  have h1 : (∫ p in quadrant, crossLeft f U z p) = ∫ t in Ici U, headSlice f U z t := by
    rw [quadrant, Measure.volume_eq_prod] at hL ⊢
    rw [setIntegral_prod _ hL, ← half_plus (headSlice f U z) U]
    apply integral_congr_ae
    filter_upwards with r
    exact head_minus (plane f z (U+r)) U
  have h2 : (∫ p in quadrant, crossRight f U z p) = ∫ t in Iic U, tailSlice f U z t := by
    rw [quadrant, Measure.volume_eq_prod] at hR ⊢
    rw [setIntegral_prod _ hR, ← half_minus (tailSlice f U z) U]
    apply integral_congr_ae
    filter_upwards with r
    exact half_plus (plane f z (U-r)) U
  have hHs := intervalIntegral.integral_Iic_add_Ioi (b := U) hH.integrableOn hH.integrableOn
  have hKs := intervalIntegral.integral_Iic_add_Ioi (b := U) hK.integrableOn hK.integrableOn
  rw [← hval, causalTransform, ← hHs, ← hKs, crossings_eq_sub, discarded_eq f hU z]
  simp only [Pi.sub_apply]
  rw [integral_sub hL hR, h1, h2, integral_Ici_eq_integral_Ioi,
    show tailSlice f U z = fun t => weighted (causalKernel f) z t - headSlice f U z t from
      funext (tail_eq f hU z), integral_sub hK.integrableOn hH.integrableOn]
  ring

/-- Only two analytic transform identifications are needed after the real
crossing computation. The correction and the causal transform are common
to every cutoff and to every domain of approximation. -/
theorem signed_crossings_of_transforms (f : tests) (href : ReflectedCausal f)
    (hθ : thetaTransform = centeredXi) {E₀ : ℂ → ℂ}
    (hE : causalTransform f = multiplier f.val * deriv centeredXi + centeredXi * E₀)
    (U : ℝ) (hU : 0 ≤ U) (z : ℂ) :
    (centeredXi * primeCutoff f U) z - (multiplier f.val * deriv centeredXi + centeredXi * E₀) z =
      (∫ p in quadrant, crossings f U z p) - ∫ t in Ici 0, discarded f U z t := by
  simpa only [hθ, hE, Pi.mul_apply] using signed_cutoff_geometry f href hU z

end HilbertPolya.Weil.CutoffEstimate
