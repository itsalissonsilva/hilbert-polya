import HilbertPolya.WeilPrimeVertical
import HilbertPolya.WeilAbsoluteConvergence
import HilbertPolya.GammaBoundary
import HilbertPolya.GammaHarmonic
import HilbertPolya.PoleHalves
import HilbertPolya.XiLogDerivative

noncomputable section
open Complex MeasureTheory Filter Set
open scoped Topology FourierTransform
namespace HilbertPolya.Weil.CutoffEstimate

private theorem right_re (r : ℝ) : (rightLine r).re = 1 := by simp [rightLine]

private theorem halfResolv_bound {z : ℂ} (hz : 0 ≤ z.re) :
    ‖laplace (fun u : ℝ => (GammaResolvent.kernel u : ℂ)) z‖ ≤
      ∫ u : ℝ, GammaResolvent.kernel u := by
  apply (norm_integral_le_integral_norm _).trans
  apply integral_mono (GammaResolvent.transform hz).1.norm GammaResolvent.kernel_integrable
  intro u
  change ‖(GammaResolvent.kernel u : ℂ)*exp (-z*u)‖ ≤ GammaResolvent.kernel u
  by_cases hu : 0 < u
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (GammaResolvent.kernel_nonneg _)]
    apply mul_le_of_le_one_right (GammaResolvent.kernel_nonneg _)
    rw [Complex.norm_exp, Real.exp_le_one_iff, Complex.mul_re]
    simp only [Complex.neg_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hz) hu.le
  · simp [GammaResolvent.kernel_nonpos (le_of_not_gt hu)]

private theorem eulerVertical (z : ℂ) (hz : z.re = 1) :
    deriv centeredXi z / centeredXi z =
      1/(z+1/2) + 1/(z-1/2) + (digamma (1/4+z/2)-(Real.log Real.pi : ℝ))/2 +
        deriv riemannZeta (z+1/2) / riemannZeta (z+1/2) := by
  have hn : centeredXi z ≠ 0 := by
    intro h
    have hh := centeredXi_root_in_strip h
    norm_num [hz] at hh
  rw [centeredXi_euler_derivative (by rw [hz]; norm_num)]
  field_simp

/-- A fixed Euler vertical has at most linear logarithmic-derivative growth.
The bound uses the L¹ causal gamma resolvent and the absolute Euler series. -/
theorem centeredXi_euler_vertical_bound (hψ : GammaHarmonicLimit) :
    ∃ A ≥ (0:ℝ), ∀ z : ℂ, z.re = 1 →
      ‖deriv centeredXi z / centeredXi z‖ ≤ A * ‖z‖ := by
  obtain ⟨E,hE,hζ⟩ := zeta_logDeriv_vertical_bound
  let M := ∫ u : ℝ, GammaResolvent.kernel u
  let c : ℂ := (digamma (1/4) - (Real.log Real.pi : ℝ))/2
  have hM : 0 ≤ M := integral_nonneg GammaResolvent.kernel_nonneg
  refine ⟨4 + ‖c‖ + E + M, by positivity, fun z hz => ?_⟩
  have hn : 1 ≤ ‖z‖ := by simpa [hz] using Complex.abs_re_le_norm z
  have hrec (w : ℂ) (hw : 1/2 ≤ w.re) : ‖1/w‖ ≤ 2 := by
    rw [norm_div,norm_one]
    have H : 1/2 ≤ ‖w‖ := hw.trans ((le_abs_self _).trans (Complex.abs_re_le_norm _))
    exact (div_le_iff₀ (by linarith : 0 < ‖w‖)).mpr (by linarith)
  have ha := hrec (z+1/2) (by simp [hz] <;> norm_num)
  have hb := hrec (z-1/2) (by simp [hz] <;> norm_num)
  have hz' : 0 ≤ z.re := by rw [hz]; norm_num
  have hd := GammaResolvent.digamma_transform hψ hz'
  have hfac : (digamma (1/4+z/2)-(Real.log Real.pi : ℝ))/2 =
      c + z*laplace (fun u : ℝ => (GammaResolvent.kernel u : ℂ)) z := by
    unfold c
    linear_combination hd
  have hg : ‖(digamma (1/4+z/2)-(Real.log Real.pi : ℝ))/2‖ ≤ ‖c‖ + ‖z‖*M := by
    rw [hfac]
    apply (norm_add_le _ _).trans
    rw [norm_mul]
    gcongr
    exact halfResolv_bound hz'
  rw [eulerVertical z hz]
  have h₁ := norm_add_le (1/(z+1/2)) (1/(z-1/2))
  have h₂ := norm_add_le (1/(z+1/2)+1/(z-1/2)) ((digamma (1/4+z/2)-(Real.log Real.pi : ℝ))/2)
  have h₃ := norm_add_le (1/(z+1/2)+1/(z-1/2)+(digamma (1/4+z/2)-(Real.log Real.pi : ℝ))/2)
    (deriv riemannZeta (z+1/2) / riemannZeta (z+1/2))
  have hscale := mul_le_mul_of_nonneg_left hn (show 0 ≤ 4+‖c‖+E by positivity)
  linarith [hζ z hz]

private def fullHalf (f : tests) : Signal := gammaHalf f + polePair f +
  primeJumpHalf (fun u => ((correlation f.val f.val u).re : ℂ))

private theorem continuousAt_pole (f : tests) (a : ℝ) : ContinuousAt (causalPole f a) 0 := by
  let h := fun v : ℝ => (correlation f.val f.val v).re * Real.exp (a*v)
  have hL : Integrable h := by
    apply (integrable_real_autocorrelation_laplace f (-(a:ℂ))).re.congr
    filter_upwards with v
    simp [h,← Complex.ofReal_mul, ← Complex.ofReal_exp]
  have Hp := (hL.integrableOn (s := Iic (1:ℝ))).continuousOn_Iic_primitive_Iic
  have HH : ContinuousAt (fun t => ∫ v in Iic t, h v) 0 :=
    Hp.continuousAt (Iic_mem_nhds (by norm_num : (0:ℝ)<1))
  exact (show ContinuousAt (fun t : ℝ => Real.exp (-a*t)) 0 by fun_prop).mul HH

private theorem continuousAt_fullHalf (f : tests) : ContinuousAt (fullHalf f) 0 := by
  have Hp : ContinuousAt (polePair f) 0 :=
    (continuous_ofReal.continuousAt.comp (continuousAt_pole f (1/2))).add
      (continuous_ofReal.continuousAt.comp (continuousAt_pole f (-(1/2))))
  exact ((continuous_gammaHalf f).continuousAt.add Hp).add (continuousAt_primeJumpHalf_zero f)

private theorem fullHalf_transform (hψ : GammaHarmonicLimit) (f : tests) (z : ℂ) (hz : z.re = 1) :
    Integrable (damp (fullHalf f) z) ∧ laplace (fullHalf f) z =
      (deriv centeredXi z / centeredXi z)*multiplier f.val z := by
  let p := primeJumpHalf (fun u => ((correlation f.val f.val u).re : ℂ))
  have hW : 1/2 < z.re := by rw [hz]; norm_num
  obtain ⟨hg,eg⟩ := gammaHalf_transform hψ f (z := z) (by linarith)
  obtain ⟨hp,ep⟩ := polePair_transform f z hW
  obtain ⟨hP,eP⟩ := laplace_autocorrelation_primeJumpHalf f (z := z) hW
  have hP' : Integrable (damp p z) := hP
  have hd : damp (fullHalf f) z = damp (gammaHalf f) z + damp (polePair f) z + damp p z := by
    funext t
    simp [fullHalf,damp,p,add_mul]
  constructor
  · rw [hd]; exact (hg.add hp).add hP
  · change (∫ t, damp (fullHalf f) z t) = _
    rw [hd,integral_add' (hg.add hp) hP',integral_add' hg hp]
    change laplace (gammaHalf f) z + laplace (polePair f) z +
      laplace (primeJumpHalf (fun u => ((correlation f.val f.val u).re : ℂ))) z = _
    rw [eg,ep,eP,eulerVertical z hz]
    ring

private theorem fullHalf_zero (hψ : GammaHarmonicLimit) (f : tests) :
    2*fullHalf f 0 = ((form f.val f.val).re : ℂ) := by
  have he : translateTest 0 f = f := by
    apply Subtype.ext
    funext t
    change f.val (t-0) = f.val t
    rw [sub_zero]
  have hg := gammaHalf_reflection hψ f 0
  have hp := polePair_reflection f 0
  have heuler := primeJumpHalf_reflection f 0
  rw [he] at hg heuler
  simp only [neg_zero] at hg hp heuler
  rw [form_terms,Complex.sub_re,Complex.ofReal_sub]
  change 2*(gammaHalf f 0 + polePair f 0 + _) = _
  linear_combination -hg + hp + heuler

/-- The entire Euler-side vertical, in cycles. Every finite mixed test
combination is allowed. -/
theorem weil_full_vertical_data (hψ : GammaHarmonicLimit) (f : tests) :
    Integrable (fun r : ℝ => (deriv centeredXi (rightLine r) / centeredXi (rightLine r))*
      multiplier f.val (rightLine r)) ∧
    2*(∫ r : ℝ, (deriv centeredXi (rightLine r) / centeredXi (rightLine r))*
      multiplier f.val (rightLine r)) = ((form f.val f.val).re : ℂ) := by
  let v := damp (fullHalf f) 1
  have hp : Integrable v := (fullHalf_transform hψ f 1 (by norm_num)).1
  have hc : ContinuousAt v 0 := (continuousAt_fullHalf f).mul (by fun_prop)
  have he (r : ℝ) : 𝓕 v r = (deriv centeredXi (rightLine r) / centeredXi (rightLine r))*
      multiplier f.val (rightLine r) := by
    change 𝓕 (damp (fullHalf f) (1:ℝ)) r = _
    rw [vertical_fourier]
    simpa only [rightLine, Complex.ofReal_one] using (fullHalf_transform hψ f _ (right_re r)).2
  obtain ⟨A,hA,hD⟩ := centeredXi_euler_vertical_bound hψ
  obtain ⟨C,hC,hJ⟩ := multiplier_strip_rapid 1 3 f
  have hcont : Continuous (𝓕 v) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (innerSL ℝ).continuous₂ hp
  have hi : Integrable (𝓕 v) := by
    apply (integrable_inv_one_add_sq.const_mul (2*A*C)).mono' hcont.aestronglyMeasurable
    filter_upwards with r
    rw [he,norm_mul]
    have hb := hD _ (right_re r)
    have hj := hJ (rightLine r) (by rw [right_re]; norm_num)
    have hz : 1 ≤ ‖rightLine r‖ := by simpa [right_re] using Complex.abs_re_le_norm (rightLine r)
    have hpi : 1 ≤ 2*Real.pi := by linarith [Real.pi_gt_three]
    have hr : |r| ≤ ‖rightLine r‖ := by
      apply (le_mul_of_one_le_left (abs_nonneg r) hpi).trans
      simpa [rightLine,abs_mul,abs_of_pos Real.pi_pos] using Complex.abs_im_le_norm (rightLine r)
    have hsq : 1+r^2 ≤ 2*‖rightLine r‖^2 := by
      have H := pow_le_pow_left₀ (abs_nonneg r) hr 2
      rw [sq_abs] at H
      nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1) hz 2]
    change _ ≤ 2*A*C*(1+r^2)⁻¹
    rw [← div_eq_mul_inv,le_div_iff₀ (by positivity)]
    have H := mul_le_mul_of_nonneg_left hsq (show 0 ≤ ‖rightLine r‖*‖multiplier f.val (rightLine r)‖ by positivity)
    have H' : ‖rightLine r‖ * ‖multiplier f.val (rightLine r)‖*(1+r^2) ≤ 2*C := by nlinarith only [hj,H]
    have H'' := mul_le_mul_of_nonneg_left H' hA
    have H''' := mul_le_mul_of_nonneg_right hb (show 0 ≤ ‖multiplier f.val (rightLine r)‖*(1+r^2) by positivity)
    nlinarith only [H'',H''']
  have H : (∫ r : ℝ, 𝓕 v r) = v 0 := by
    simpa [Real.fourierInv_eq'] using hp.fourierInv_fourier_eq hi hc
  refine ⟨hi.congr (ae_of_all _ he), ?_⟩
  simp_rw [← he]
  rw [H]
  simpa [v,damp] using fullHalf_zero hψ f

theorem weil_full_vertical (hψ : GammaHarmonicLimit) (f : tests) :
    2*(∫ r : ℝ, (deriv centeredXi (rightLine r) / centeredXi (rightLine r))*
      multiplier f.val (rightLine r)) = ((form f.val f.val).re : ℂ) :=
  (weil_full_vertical_data hψ f).2

theorem integrable_full_vertical_angular (hψ : GammaHarmonicLimit) (f : tests) :
    Integrable (fun t : ℝ => (deriv centeredXi (1+(t:ℂ)*I) / centeredXi (1+(t:ℂ)*I))*
      multiplier f.val (1+(t:ℂ)*I)) :=
  (integrable_comp_mul_left_iff _ (by positivity : 2*Real.pi ≠ 0)).mp (weil_full_vertical_data hψ f).1

/-- Global right vertical in angular normalization, including both
orientations in the original prime-side form. -/
theorem weil_full_vertical_angular (hψ : GammaHarmonicLimit) (f : tests) :
    (Real.pi : ℂ)⁻¹ * (∫ t : ℝ, (deriv centeredXi (1+(t:ℂ)*I) / centeredXi (1+(t:ℂ)*I))*
      multiplier f.val (1+(t:ℂ)*I)) = ((form f.val f.val).re : ℂ) := by
  let F (t : ℝ) := (deriv centeredXi (1+(t:ℂ)*I) / centeredXi (1+(t:ℂ)*I))*
    multiplier f.val (1+(t:ℂ)*I)
  have h := weil_full_vertical hψ f
  change 2*(∫ r : ℝ, F ((2*Real.pi)*r)) = _ at h
  rw [Measure.integral_comp_mul_left,abs_of_pos (inv_pos.mpr (by positivity)),Complex.real_smul] at h
  push_cast at h
  change (Real.pi : ℂ)⁻¹ * (∫ t, F t) = _
  rw [← h]
  field_simp

theorem centeredXi_euler_vertical_identity (f : tests) :
    (Real.pi : ℂ)⁻¹ * (∫ t : ℝ, (deriv centeredXi (1+(t:ℂ)*I) / centeredXi (1+(t:ℂ)*I))*
      multiplier f.val (1+(t:ℂ)*I)) = ((form f.val f.val).re : ℂ) :=
  weil_full_vertical_angular GammaEuler.harmonic_limit f

end HilbertPolya.Weil.CutoffEstimate

