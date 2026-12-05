import HilbertPolya.PrimeJumpTransform
import HilbertPolya.VerticalInversion
import HilbertPolya.WeilStripDecay
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

noncomputable section
open Complex MeasureTheory Filter Set
open scoped FourierTransform Topology
namespace HilbertPolya.Weil.CutoffEstimate

private def htest (f : tests) : Signal := fun t => ((correlation f.val f.val t).re : ℂ)

private theorem continuous_htest (f : tests) : Continuous (htest f) := by
  let g : Signal := fun t => star (f.val (-t))
  obtain ⟨hs,hc⟩ := test_regular f
  have hg : Continuous g := (hs.continuous.comp continuous_neg).star
  have hcg : HasCompactSupport g := (hc.comp_homeomorph (Homeomorph.neg ℝ)).comp_left (star_zero ℂ)
  have hb := (hcg.norm.isCompact_range hg.norm).bddAbove
  have hfI : Integrable f.val volume := hs.continuous.integrable_of_hasCompactSupport hc
  have hconv := hb.continuous_convolution_right_of_integrable (ContinuousLinearMap.mul ℂ ℂ)
    hfI hg
  have hcorr : Continuous (correlation f.val f.val) := by
    change Continuous (fun t : ℝ => ∫ u : ℝ, f.val u * star (f.val (-(t-u)))) at hconv
    rw [show correlation f.val f.val = (fun t : ℝ => ∫ u : ℝ, f.val u * star (f.val (u-t)))
      from funext fun _ => rfl]
    simpa only [neg_sub] using hconv
  exact continuous_ofReal.comp (continuous_re.comp hcorr)

private theorem primeJump_continuousAt_zero (f : tests) : ContinuousAt (primeJumpHalf (htest f)) 0 := by
  obtain ⟨R,hR⟩ := exists_correlation_radius f f
  have hlog : Tendsto (fun n : ℕ => Real.log (n:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hlog.eventually_gt_atTop (R+1))
  let term (n : ℕ) (t : ℝ) := -((ArithmeticFunction.vonMangoldt n / Real.sqrt n : ℝ):ℂ) *
    htest f (t-Real.log n)
  have hct (n : ℕ) : Continuous (term n) :=
    continuous_const.mul ((continuous_htest f).comp (continuous_id.sub continuous_const))
  apply (continuous_finsetSum (Finset.range N) (fun n _ => hct n)).continuousAt.congr_of_eventuallyEq
  filter_upwards [gt_mem_nhds (by norm_num : (0:ℝ)<1)] with t ht
  apply tsum_eq_sum
  intro n hn
  have hl := hN n (Nat.le_of_not_gt (fun he => hn (Finset.mem_range.mpr he)))
  have hbig : R < ‖t-Real.log n‖ := by rw [Real.norm_eq_abs]; linarith [neg_le_abs (t-Real.log n)]
  simp [htest,hR _ hbig]

theorem continuousAt_primeJumpHalf_zero (f : tests) :
    ContinuousAt (primeJumpHalf (fun u => ((correlation f.val f.val u).re : ℂ))) 0 :=
  primeJump_continuousAt_zero f

/-- The Fourier frequency in cycles is r, so the angular height is 2*pi*r. -/
def rightLine (r : ℝ) : ℂ := 1 + (2*Real.pi*r : ℝ)*I

/-- Exact right vertical side, including its sign and its Fourier measure.
Fourier inversion is applied at the actual continuity point t = 0. -/
theorem weil_prime_vertical (f : tests) :
    (∫ r : ℝ, (deriv riemannZeta (rightLine r+1/2) / riemannZeta (rightLine r+1/2)) *
      multiplier f.val (rightLine r)) =
    ∑' n : ℕ, -((ArithmeticFunction.vonMangoldt n / Real.sqrt n : ℝ):ℂ) *
      ((correlation f.val f.val (-Real.log n)).re : ℂ) := by
  let p := primeJumpHalf (htest f)
  let v := damp p 1
  have hp : Integrable v := (laplace_autocorrelation_primeJumpHalf f (z := 1) (by norm_num)).1
  have hc : ContinuousAt v 0 := (primeJump_continuousAt_zero f).mul (by fun_prop)
  have hre (r : ℝ) : (rightLine r).re = 1 := by simp [rightLine]
  have he (r : ℝ) : 𝓕 v r = (deriv riemannZeta (rightLine r+1/2) / riemannZeta (rightLine r+1/2)) *
      multiplier f.val (rightLine r) := by
    change 𝓕 (damp p (1:ℝ)) r = _
    rw [vertical_fourier]
    rw [show p = primeJumpHalf (fun u : ℝ => ((correlation f.val f.val u).re : ℂ))
      from congrArg primeJumpHalf (funext fun _ => rfl : htest f = _)]
    simpa only [rightLine,Complex.ofReal_one] using
      (laplace_autocorrelation_primeJumpHalf f (z := rightLine r) (by rw [hre]; norm_num)).2
  obtain ⟨A,hA,hζ⟩ := zeta_logDeriv_vertical_bound
  obtain ⟨C,hC,hJ⟩ := multiplier_strip_rapid 1 2 f
  have hcont : Continuous (𝓕 v) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (innerSL ℝ).continuous₂ hp
  have hi : Integrable (𝓕 v) := by
    apply (integrable_inv_one_add_sq.const_mul (2*A*C)).mono' hcont.aestronglyMeasurable
    filter_upwards with r
    rw [he,norm_mul]
    have hb := hζ _ (hre r)
    have hj := hJ (rightLine r) (by rw [hre]; norm_num)
    have hz : 1 ≤ ‖rightLine r‖ := by simpa [hre] using Complex.abs_re_le_norm (rightLine r)
    have hpi : 1 ≤ 2*Real.pi := by linarith [Real.pi_gt_three]
    have hr : |r| ≤ ‖rightLine r‖ := by
      apply (le_mul_of_one_le_left (abs_nonneg r) hpi).trans
      simpa [rightLine,abs_mul,abs_of_pos Real.pi_pos] using Complex.abs_im_le_norm (rightLine r)
    have hsq : 1+r^2 ≤ 2*‖rightLine r‖^2 := by
      have H := pow_le_pow_left₀ (abs_nonneg r) hr 2
      rw [sq_abs] at H
      nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1) hz 2]
    have hpos : 0 < 1+r^2 := by positivity
    change _ ≤ 2*A*C*(1+r^2)⁻¹
    rw [← div_eq_mul_inv]
    apply (le_div_iff₀ hpos).mpr
    have hprod := mul_le_mul_of_nonneg_left hsq (norm_nonneg (multiplier f.val (rightLine r)))
    have hsmall : ‖multiplier f.val (rightLine r)‖ * (1+r^2) ≤ 2*C := by nlinarith only [hprod,hj]
    have H := mul_le_mul hb hsmall (by positivity) hA
    nlinarith only [H]
  have H : (∫ r : ℝ, 𝓕 v r) = v 0 := by
    simpa [Real.fourierInv_eq'] using hp.fourierInv_fourier_eq hi hc
  change (∫ r : ℝ, _) = _
  simp_rw [← he]
  simpa [v,damp,p,primeJumpHalf,htest] using H

/-- With angular frequency, the same right-side integral has measure
`dt/(2*pi)`, agreeing with the normalization of the prime form. -/
theorem weil_prime_vertical_angular (f : tests) :
    ((2*(Real.pi:ℂ))⁻¹) * (∫ t : ℝ, (deriv riemannZeta (1+(t:ℂ)*I+1/2) /
      riemannZeta (1+(t:ℂ)*I+1/2)) * multiplier f.val (1+(t:ℂ)*I)) =
    ∑' n : ℕ, -((ArithmeticFunction.vonMangoldt n / Real.sqrt n : ℝ):ℂ) *
      ((correlation f.val f.val (-Real.log n)).re : ℂ) := by
  let F (t : ℝ) := (deriv riemannZeta (1+(t:ℂ)*I+1/2) /
    riemannZeta (1+(t:ℂ)*I+1/2)) * multiplier f.val (1+(t:ℂ)*I)
  have h := weil_prime_vertical f
  change (∫ r : ℝ, F ((2*Real.pi)*r)) = _ at h
  rw [Measure.integral_comp_mul_left,abs_of_pos (inv_pos.mpr (by positivity)),Complex.real_smul] at h
  simpa only [Complex.ofReal_inv,Complex.ofReal_mul,Complex.ofReal_ofNat,F] using h

end HilbertPolya.Weil.CutoffEstimate
