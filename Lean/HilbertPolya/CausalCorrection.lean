import HilbertPolya.CrossingGeometry

noncomputable section
open Complex Filter MeasureTheory Set
open scoped Topology
namespace HilbertPolya.Weil.CutoffEstimate

def positivePart (f : tests) : Signal := (Ici (0 : ℝ)).indicator (fun t => (primeCorrelation f t : ℂ))

/-- The discrepancy lives on the original compact test scale as soon as
the oriented density has a lower support bound and its reflection recovers B. -/
theorem compact_discrepancy_of_lower_support (f : tests) (a : Signal)
    (hR : ∃ R : ℝ, ∀ t : ℝ, t < -R → a t = 0)
    (hs : ∀ t : ℝ, (primeCorrelation f t : ℂ) = a t + a (-t)) :
    HasCompactSupport (positivePart f - a) := by
  obtain ⟨R,hR⟩ := hR
  apply HasCompactSupport.intro' (isCompact_Icc (a := -|R|) (b := |R|)) isClosed_Icc
  intro t ht
  by_cases hp : 0 ≤ t
  · have hb : |R| < t := lt_of_not_ge fun he => ht ⟨by linarith [abs_nonneg R],he⟩
    simp [positivePart, hp, hs t, hR (-t) (by linarith [le_abs_self R])]
  · have hb : t < -|R| := lt_of_not_ge fun he => ht ⟨he,by linarith [abs_nonneg R]⟩
    simp [positivePart, hp, hR t (by linarith [le_abs_self R])]

private theorem positive_part_weight (f : tests) (z : ℂ) (t : ℝ) :
    positivePart f t * exp (-z*t) =
      (Ici (0 : ℝ)).indicator (weighted (primeCorrelation f) z) t := by
  by_cases ht : t ∈ Ici (0 : ℝ) <;> simp [positivePart, ht, weighted]

theorem positive_part_integrable (f : tests) {z : ℂ} (hz : 1 < z.re) :
    Integrable (fun t => positivePart f t * exp (-z*t)) := by
  obtain ⟨C,hC,hB⟩ := exists_primeCorrelation_exp_abs f
  simp_rw [positive_part_weight]
  apply (integrable_indicator_iff measurableSet_Ici).mpr
  have hi : IntegrableOn (fun t : ℝ => Real.exp ((1-z.re)*t)) (Ici 0) :=
    Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi (integrableOn_exp_mul_Ioi (by linarith) 0)
  have hbm := measurable_primeCorrelation f
  apply (hi.const_mul C).mono' (by unfold weighted; fun_prop)
  filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
  simp only [weighted, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp,
    Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  calc
    _ ≤ (C * Real.exp t) * Real.exp (-z.re*t) := mul_le_mul_of_nonneg_right
      (by simpa [abs_of_nonneg (show 0 ≤ t from ht)] using hB t) (Real.exp_pos _).le
    _ = _ := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring

/-- The transform of the causal convolution factors on its initial
half-plane of absolute convergence, before applying any null identity. -/
theorem causal_transform_right (f : tests) {z : ℂ} (hz : 1 < z.re) :
    causalTransform f z = thetaTransform z * laplace (positivePart f) z := by
  let h := fun t : ℝ => positivePart f t * exp (-z*t)
  have hb : Integrable h := positive_part_integrable f hz
  have hθ := integrable_weighted measurable_theta theta_exp_bound z
  have he : weighted (causalKernel f) z =
      convolution h (weighted theta z) (ContinuousLinearMap.mul ℂ ℂ) volume := by
    funext t
    change ((∫ u in Ici (0 : ℝ), theta (t-u)*primeCorrelation f u : ℝ) : ℂ) * exp (-z*t) =
      ∫ u, h u * weighted theta z (t-u)
    have hc : ((∫ u in Ici (0 : ℝ), theta (t-u)*primeCorrelation f u : ℝ) : ℂ) =
        ∫ u in Ici (0 : ℝ), ((theta (t-u)*primeCorrelation f u : ℝ) : ℂ) :=
      integral_complex_ofReal.symm
    rw [hc, ← integral_mul_const,
      ← integral_indicator measurableSet_Ici]
    apply integral_congr_ae
    filter_upwards with u
    by_cases hu : u ∈ Ici (0 : ℝ)
    · simp only [h, positivePart, weighted, Set.indicator_of_mem hu, Complex.ofReal_sub, Complex.ofReal_mul]
      have hsum : exp (-z*(t : ℂ)) = exp (-z*u)*exp (-z*((t : ℂ)-u)) := by
        rw [← Complex.exp_add]; congr 1; ring
      rw [hsum]
      ring
    · simp [h, positivePart, hu]
  rw [causalTransform, he, integral_convolution _ hb hθ]
  change laplace (positivePart f) z * thetaTransform z = _
  ring

/-- A compact discrepancy between the positive half of the correlation and
the causal prime-side distribution produces one entire correction for all
cutoffs. Only the Euler half-plane is required for the distribution's
Laplace identity; analytic continuation then extends the product identity. -/
theorem correction_of_causal_transform (f : tests) (href : ReflectedCausal f)
    (hθ : thetaTransform = centeredXi) (a : Signal) (hc : HasCompactSupport (positivePart f - a))
    (hi : ∀ z : ℂ, 1 < z.re → Integrable (fun t => a t * exp (-z*t)))
    (hA : ∀ z : ℂ, 1 < z.re → centeredXi z * laplace a z = multiplier f.val z * deriv centeredXi z) :
    ∃ E₀ : ℂ → ℂ, Differentiable ℂ E₀ ∧
      causalTransform f = multiplier f.val * deriv centeredXi + centeredXi * E₀ := by
  let E₀ := laplace (positivePart f - a)
  have hE := differentiable_laplace_compact hc
  refine ⟨E₀,hE,?_⟩
  have hJ := differentiable_test_multiplier f
  have hM := differentiable_centeredXi
  have hM' : Differentiable ℂ (deriv centeredXi) := hM.deriv
  apply AnalyticOnNhd.eq_of_eventuallyEq (𝕜 := ℂ)
    (fun z _ => (differentiable_causalTransform f href).analyticAt z)
    (fun z _ => ((hJ.mul hM').add (hM.mul hE)).analyticAt z)
    (z₀ := (2 : ℂ))
  have hs : ∀ᶠ z : ℂ in 𝓝 2, 1 < z.re :=
    (isOpen_lt (continuous_const (y := (1 : ℝ))) Complex.continuous_re).mem_nhds
      (show 1 < (2 : ℂ).re by norm_num)
  filter_upwards [hs] with z hz
  have hsub : E₀ z = laplace (positivePart f) z - laplace a z := by
    dsimp only [E₀, laplace, Pi.sub_apply]
    simp_rw [sub_mul]
    exact integral_sub (positive_part_integrable f hz) (hi z hz)
  simp only [Pi.add_apply, Pi.mul_apply]
  change causalTransform f z = multiplier f.val z * deriv centeredXi z + centeredXi z * E₀ z
  rw [causal_transform_right f hz, hθ, hsub, ← hA z hz]
  ring

end HilbertPolya.Weil.CutoffEstimate
