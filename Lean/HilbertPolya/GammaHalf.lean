import HilbertPolya.GammaResolvent
import HilbertPolya.LaggedPrimeTest
import HilbertPolya.VerticalInversion
import HilbertPolya.WeilPairing

noncomputable section
open Complex Filter MeasureTheory Set
open scoped ContDiff
namespace HilbertPolya.Weil.CutoffEstimate

private def lagC (f : tests) : Signal := fun t => (lagTest f t : ℂ)
private def q : Signal := fun t => (GammaResolvent.kernel t : ℂ)
private def c₀ : ℂ := (digamma (1/4) - (Real.log Real.pi : ℝ))/2

/-- The archimedean half-density uses one derivative of the actual test
and convolution with a single integrable kernel. -/
def gammaHalf (f : tests) (t : ℝ) : ℂ := c₀ * lagC f t + signalConv q (deriv (lagC f)) t

private theorem reg (f : tests) : ContDiff ℝ ∞ (lagC f) ∧ HasCompactSupport (lagC f) :=
  ⟨Complex.ofRealCLM.contDiff.comp (lagTest_regular f).1,
    (lagTest_regular f).2.comp_left Complex.ofReal_zero⟩

private theorem integrable_lag_deriv (f : tests) (z : ℂ) :
    Integrable (damp (deriv (lagC f)) z) :=
  (((contDiff_infty_iff_deriv.mp (reg f).1).2.continuous).mul
    (show Continuous (fun t : ℝ => exp (-z*t)) by fun_prop)).integrable_of_hasCompactSupport
    (reg f).2.deriv.mul_right

theorem continuous_gammaHalf (f : tests) : Continuous (gammaHalf f) := by
  obtain ⟨hC,hS⟩ := reg f
  have hd := (contDiff_infty_iff_deriv.mp hC).2.continuous
  have hB := (hS.deriv.isCompact_range hd).isBounded.exists_norm_le
  obtain ⟨B,hB⟩ := hB
  have hb : BddAbove (range (fun u => ‖deriv (lagC f) u‖)) := by
    refine ⟨B,?_⟩
    rintro _ ⟨t,rfl⟩
    exact hB _ ⟨t,rfl⟩
  have hq : Integrable q := Complex.ofRealCLM.integrable_comp (μ := volume) GammaResolvent.kernel_integrable
  exact (continuous_const.mul hC.continuous).add
    (hb.continuous_convolution_right_of_integrable (ContinuousLinearMap.mul ℂ ℂ) hq hd)

theorem gammaHalf_lower_support (f : tests) : ∃ R : ℝ, ∀ t : ℝ, t < -R → gammaHalf f t = 0 := by
  have hc := (reg f).2
  obtain ⟨R,hR⟩ := hc.isBounded.exists_norm_le
  obtain ⟨S,hS⟩ := hc.deriv.isBounded.exists_norm_le
  refine ⟨max R S,fun t ht => ?_⟩
  have hl : lagC f t = 0 := by
    by_contra hn
    have hv := hR t (subset_tsupport _ hn)
    rw [Real.norm_eq_abs] at hv
    linarith [neg_le_abs t,le_max_left R S]
  have he (u : ℝ) : q u * deriv (lagC f) (t-u) = 0 := by
    by_cases hu : u ≤ 0
    · simp [q,GammaResolvent.kernel_nonpos hu]
    · apply mul_eq_zero.mpr
      right
      by_contra hn
      have hv := hS _ (subset_tsupport _ hn)
      rw [Real.norm_eq_abs] at hv
      linarith [neg_le_abs (t-u),le_max_right R S]
  change c₀ * lagC f t + (∫ u, q u * deriv (lagC f) (t-u)) = 0
  simp [he,hl]

/-- Exact right half-plane symbol for the concrete causal gamma density.
The hypothesis is the classical Euler harmonic limit for gamma alone. -/
theorem gammaHalf_transform
    (hψ : ∀ s : ℂ, 0 < s.re →
      Tendsto (fun N : ℕ => (Real.log N : ℝ) - ∑ n ∈ Finset.range (N+1), 1/(s+(n:ℂ)))
        atTop (nhds (digamma s))) (f : tests) {z : ℂ} (hz : 0 ≤ z.re) :
    Integrable (damp (gammaHalf f) z) ∧ laplace (gammaHalf f) z =
      ((digamma (1/4+z/2) - (Real.log Real.pi : ℝ))/2) * multiplier f.val z := by
  have hq := (GammaResolvent.transform hz).1
  have hC : Integrable (damp (lagC f) z) := integrable_real_autocorrelation_laplace f z
  obtain ⟨hConv,hFac⟩ := laplace_convolution q (deriv (lagC f)) z hq (integrable_lag_deriv f z)
  have hJ : laplace (lagC f) z = multiplier f.val z := laplace_real_autocorrelation f z
  have hd : damp (gammaHalf f) z = (fun t => c₀ * damp (lagC f) z t) +
      damp (signalConv q (deriv (lagC f))) z := by
    funext t
    simp [damp,gammaHalf]
    ring
  constructor
  · rw [hd]
    exact (hC.const_mul _).add hConv
  · change (∫ t, damp (gammaHalf f) z t) = _
    rw [hd]
    simp only [Pi.add_apply]
    rw [integral_add (hC.const_mul c₀) hConv, integral_const_mul]
    change c₀ * laplace (lagC f) z + laplace (signalConv q (deriv (lagC f))) z = _
    rw [hFac,laplace_deriv (reg f).1 (reg f).2,hJ]
    change c₀ * _ + laplace (fun t : ℝ => (GammaResolvent.kernel t : ℂ)) z * (z * _) = _
    have h := GammaResolvent.digamma_transform hψ hz
    unfold c₀
    linear_combination -(multiplier f.val z) * h

end HilbertPolya.Weil.CutoffEstimate
