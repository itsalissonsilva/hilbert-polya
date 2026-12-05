import HilbertPolya.WeilPairing
import HilbertPolya.PrimeContinuity
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

noncomputable section
open Complex MeasureTheory Filter
namespace HilbertPolya.Weil.CutoffEstimate

/-- Positive translations of the prime-power atoms, including their sign
in the prime-side Weil form. -/
def primeJumpHalf (g : Signal) (t : ℝ) : ℂ :=
  ∑' n : ℕ, -((ArithmeticFunction.vonMangoldt n / Real.sqrt n : ℝ) : ℂ) *
    g (t - Real.log n)

private def coeff (n : ℕ) : ℂ := -((ArithmeticFunction.vonMangoldt n / Real.sqrt n : ℝ) : ℂ)
private def tilted (z : ℂ) (n : ℕ) := coeff n * exp (-z*(Real.log n : ℝ))
private def von (n : ℕ) : ℂ := ArithmeticFunction.vonMangoldt n

private def realCorr (f : tests) : Signal := fun u => ((correlation f.val f.val u).re : ℂ)

private theorem half_finite (f : tests) (t : ℝ) :
    (Function.support fun n : ℕ => coeff n * realCorr f (t - Real.log n)).Finite := by
  obtain ⟨R,hR⟩ := exists_correlation_radius f f
  have hlog : Filter.Tendsto (fun n : ℕ => Real.log (n : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp (hlog.eventually_gt_atTop (R+t))
  apply (Finset.range N).finite_toSet.subset
  intro n hn
  change n ∈ Finset.range N
  by_contra h
  have hb := hN n (Nat.le_of_not_gt (fun hlt => h (Finset.mem_range.mpr hlt)))
  apply hn
  have hd : R < ‖t-Real.log n‖ := by rw [Real.norm_eq_abs]; linarith [neg_le_abs (t-Real.log n)]
  simp [realCorr,hR _ hd]

/-- Adding the causal prime part to its reflection recovers the two jumps in
the original translated Weil form, for the whole complex test space. -/
theorem primeJumpHalf_reflection (f : tests) (t : ℝ) :
    primeJumpHalf (fun u => ((correlation f.val f.val u).re : ℂ)) t +
    primeJumpHalf (fun u => ((correlation f.val f.val u).re : ℂ)) (-t) =
    -(((∑' n : ℕ, primeTerm (translateTest t f) f n).re : ℝ) : ℂ) := by
  have hplus : Summable (fun n : ℕ => coeff n * realCorr f (t-Real.log n)) :=
    summable_of_hasFiniteSupport (half_finite f t)
  have hminus : Summable (fun n : ℕ => coeff n * realCorr f (-t-Real.log n)) :=
    summable_of_hasFiniteSupport (half_finite f (-t))
  change (∑' n : ℕ, coeff n * realCorr f (t-Real.log n)) +
    (∑' n : ℕ, coeff n * realCorr f (-t-Real.log n)) = _
  rw [← hplus.tsum_add hminus, Complex.re_tsum (summable_of_hasFiniteSupport (primeTerm_finiteSupport _ _)),
    Complex.ofReal_tsum, ← tsum_neg]
  apply tsum_congr
  intro n
  simp only [coeff, realCorr, primeTerm, corr_shift_test, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, Complex.add_re,
    Complex.ofReal_mul, Complex.ofReal_add]
  rw [show -t-Real.log n = -(Real.log n+t) by ring, real_autocorrelation_even,
    show t-Real.log n = -Real.log n+t by ring]
  ring

/-- The positive-lag half has a lower bound for its support inherited from
the compactly supported test, despite the unbounded sequence of prime atoms. -/
theorem primeJumpHalf_lower_support (f : tests) :
    ∃ R : ℝ, ∀ t : ℝ, t < -R →
      primeJumpHalf (fun u => ((correlation f.val f.val u).re : ℂ)) t = 0 := by
  obtain ⟨R,hR⟩ := exists_correlation_radius f f
  refine ⟨R,fun t ht => ?_⟩
  unfold primeJumpHalf
  have he (n : ℕ) : -((ArithmeticFunction.vonMangoldt n / Real.sqrt n : ℝ) : ℂ) *
      ((correlation f.val f.val (t-Real.log n)).re : ℂ) = 0 := by
    rcases n.eq_zero_or_pos with rfl | hn
    · simp
    have hlog : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
    have hd : R < ‖t-Real.log n‖ := by rw [Real.norm_eq_abs]; linarith [neg_le_abs (t-Real.log n)]
    simp [hR _ hd]
  simp only [he, tsum_zero]

private theorem tilted_eq (z : ℂ) (n : ℕ) :
    tilted z n = -LSeries.term von (z+1/2) n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [tilted, coeff]
  have hnc : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  have hp : exp (-z*(Real.log n : ℝ)) = ((n : ℂ)^z)⁻¹ := by
    rw [Complex.cpow_def_of_ne_zero hnc, ← Complex.exp_neg, Complex.natCast_log]
    congr 1
    ring
  rw [tilted, hp, LSeries.term_of_ne_zero hn, Complex.cpow_add _ _ hnc]
  unfold coeff von
  rw [Complex.ofReal_div, Real.sqrt_eq_rpow, Complex.ofReal_cpow (Nat.cast_nonneg n)]
  push_cast
  ring

private theorem summable_tilted_norm {z : ℂ} (hz : 1/2 < z.re) :
    Summable fun n => ‖tilted z n‖ := by
  have h : 1 < (z+1/2).re := by simp; linarith
  have H : Summable (LSeries.term von (z+1/2)) := ArithmeticFunction.LSeriesSummable_vonMangoldt h
  simpa only [tilted_eq, norm_neg] using H.norm

private theorem tsum_tilted {z : ℂ} (hz : 1/2 < z.re) :
    ∑' n : ℕ, tilted z n = deriv riemannZeta (z+1/2) / riemannZeta (z+1/2) := by
  have h : 1 < (z+1/2).re := by simp; linarith
  simp only [tilted_eq, tsum_neg]
  change -LSeries von (z+1/2) = _
  rw [show LSeries von (z+1/2) = _ from ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div h]
  ring

/-- The absolutely convergent prime series gives one majorant on the
complete vertical line through s = 3/2, including negative heights. -/
theorem zeta_logDeriv_vertical_bound :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ z : ℂ, z.re = 1 →
      ‖deriv riemannZeta (z+1/2) / riemannZeta (z+1/2)‖ ≤ A := by
  refine ⟨∑' n, ‖tilted 1 n‖, tsum_nonneg (fun _ => norm_nonneg _), fun z hz => ?_⟩
  have h : 1/2 < z.re := by rw [hz]; norm_num
  rw [← tsum_tilted h]
  apply (norm_tsum_le_tsum_norm (summable_tilted_norm h)).trans_eq
  apply tsum_congr
  intro n
  simp only [tilted,norm_mul,Complex.norm_exp,Complex.mul_re,Complex.neg_re,
    Complex.neg_im,Complex.ofReal_im,Complex.ofReal_re,mul_zero,sub_zero,hz,Complex.one_re]

private def moved (g : Signal) (z : ℂ) (n : ℕ) (t : ℝ) :=
  tilted z n * (g (t-Real.log n) * exp (-z*((t-Real.log n : ℝ) : ℂ)))

private theorem sum_moved (g : Signal) (z : ℂ) (t : ℝ) :
    ∑' n : ℕ, moved g z n t = primeJumpHalf g t * exp (-z*t) := by
  rw [primeJumpHalf, ← tsum_mul_right]
  apply tsum_congr
  intro n
  have he : exp (-z*(Real.log n : ℝ)) * exp (-z*((t-Real.log n : ℝ) : ℂ)) = exp (-z*t) := by
    rw [←Complex.exp_add, Complex.ofReal_sub]
    congr 1
    ring
  change coeff n * exp (-z*(Real.log n : ℝ)) * (g _ * exp _) = coeff n * g _ * exp _
  rw [← he]
  ring

/-- The complete oriented prime-power contribution has its Euler-logarithmic
derivative on the half-plane of absolute convergence. The interchange uses
summability of the translated L¹ norms before using the Euler identity. -/
theorem laplace_primeJumpHalf (g : Signal) {z : ℂ} (hz : 1/2 < z.re)
    (hm : Measurable g) (hg : Integrable (fun u : ℝ => g u * exp (-z*u))) :
    Integrable (fun t : ℝ => primeJumpHalf g t * exp (-z*t)) ∧
    laplace (primeJumpHalf g) z = (deriv riemannZeta (z+1/2) / riemannZeta (z+1/2)) * laplace g z := by
  let w : Signal := fun u => g u * exp (-z*u)
  have hI (n : ℕ) : Integrable (moved g z n) :=
    (hg.comp_sub_right (Real.log n)).const_mul _
  have hN (n : ℕ) : (∫ t : ℝ, ‖moved g z n t‖) = ‖tilted z n‖ * ∫ t, ‖w t‖ := by
    change (∫ t : ℝ, ‖tilted z n * w (t-Real.log n)‖) = _
    simp_rw [norm_mul]
    rw [integral_const_mul, integral_sub_right_eq_self (fun t => ‖w t‖)]
  have hsum : Summable fun n : ℕ => ∫ t : ℝ, ‖moved g z n t‖ := by
    simp_rw [hN]
    exact (summable_tilted_norm hz).mul_right _
  have hval (n : ℕ) : (∫ t, moved g z n t) = tilted z n * laplace g z := by
    change (∫ t : ℝ, tilted z n * w (t-Real.log n)) = _
    rw [integral_const_mul, integral_sub_right_eq_self w]
    rfl
  constructor
  · let H := fun p : ℕ × ℝ => moved g z p.1 p.2
    have hH : Measurable H := by
      apply measurable_from_prod_countable_right
      intro n
      change Measurable (fun t : ℝ => tilted z n * (g (t-Real.log n) * exp (-z*((t-Real.log n : ℝ) : ℂ))))
      have hE : Measurable (fun t : ℝ => exp (-z*((t-Real.log n : ℝ) : ℂ))) := by fun_prop
      have hdiff : Measurable (fun t : ℝ => t-Real.log n) := measurable_id.sub measurable_const
      exact (show Measurable (fun _ : ℝ => tilted z n) from measurable_const).mul ((hm.comp hdiff).mul hE)
    have hprod : Integrable H (Measure.count.prod volume) := by
      apply (integrable_prod_iff hH.aestronglyMeasurable).mpr
      refine ⟨ae_of_all _ hI, integrable_count_iff.mpr ?_⟩
      have hn (n : ℕ) : 0 ≤ ∫ t : ℝ, ‖moved g z n t‖ := integral_nonneg fun _ => norm_nonneg _
      simpa only [H, Real.norm_eq_abs, abs_of_nonneg (hn _)] using hsum
    apply hprod.integral_prod_right.congr
    filter_upwards [hprod.prod_left_ae] with t ht
    rw [integral_countable ht]
    simpa [H, measureReal_def] using sum_moved g z t
  change (∫ t : ℝ, primeJumpHalf g t * exp (-z*t)) = _
  simp_rw [← sum_moved g z]
  rw [← integral_tsum_of_summable_integral_norm hI hsum]
  simp_rw [hval]
  rw [tsum_mul_right, tsum_tilted hz]

theorem laplace_autocorrelation_primeJumpHalf (f : tests) {z : ℂ} (hz : 1/2 < z.re) :
    Integrable (fun t : ℝ => primeJumpHalf (fun u => ((correlation f.val f.val u).re : ℂ)) t *
      exp (-z*t)) ∧
    laplace (primeJumpHalf (fun u => ((correlation f.val f.val u).re : ℂ))) z =
      (deriv riemannZeta (z+1/2) / riemannZeta (z+1/2)) * multiplier f.val z := by
  have hcont := (test_regular f).1.continuous
  have hm : Continuous (fun p : ℝ × ℝ => f.val p.2 * star (f.val (p.2-p.1))) :=
    (hcont.comp continuous_snd).mul ((hcont.comp (continuous_snd.sub continuous_fst)).star)
  have hcorr : Measurable (correlation f.val f.val) :=
    (hm.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable
  have h := laplace_primeJumpHalf (fun u => ((correlation f.val f.val u).re : ℂ)) hz
    (Complex.measurable_ofReal.comp (Complex.measurable_re.comp hcorr))
    (integrable_real_autocorrelation_laplace f z)
  rw [laplace_real_autocorrelation] at h
  exact h

end HilbertPolya.Weil.CutoffEstimate
