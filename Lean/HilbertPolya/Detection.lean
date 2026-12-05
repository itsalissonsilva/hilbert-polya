import HilbertPolya.WeilTransfer
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! Separation of complex evaluation points by compact smooth pole-free tests. -/

noncomputable section
open Complex Filter MeasureTheory
open scoped Topology ContDiff

namespace HilbertPolya.Weil

private def weight (z : ℂ) (u : ℝ) := exp (-z * u)

private theorem weight_deriv (z : ℂ) (u : ℝ) :
    HasDerivAt (weight z) (-z * weight z u) u := by
  change HasDerivAt (fun t : ℝ => exp (-z * (t : ℂ))) (-z * exp (-z * (u : ℂ))) u
  simpa [mul_comm] using (((hasDerivAt_id' (u : ℂ)).const_mul (-z)).cexp.comp_ofReal)

private theorem weighted_integrable {h : Signal} (hs : Continuous h) (hc : HasCompactSupport h)
    (z : ℂ) : Integrable (fun u => h u * weight z u) :=
  (hs.mul (continuous_iff_continuousAt.mpr fun u =>
    (weight_deriv z u).continuousAt)).integrable_of_hasCompactSupport hc.mul_right

theorem laplace_deriv {h : Signal} (hs : ContDiff ℝ ∞ h) (hc : HasCompactSupport h) (z : ℂ) :
    laplace (deriv h) z = z * laplace h z := by
  have hd := contDiff_infty_iff_deriv.mp hs
  have hg := weighted_integrable hs.continuous hc z
  have hg' := weighted_integrable hd.2.continuous hc.deriv z
  have hv : Integrable (h * fun t => -z * weight z t) := by
    convert hg.const_mul (-z) using 1
    funext t
    change h t * (-z * weight z t) = -z * (h t * weight z t)
    ring
  have hparts := integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := h) (u' := deriv h) (v := weight z) (v' := fun t => -z * weight z t)
    (fun t _ => (hd.1 t).hasDerivAt) (fun t _ => weight_deriv z t) hv hg' hg
  have heq : (∫ t : ℝ, h t * (-z * weight z t)) = -z * laplace h z := calc
    _ = ∫ t : ℝ, -z * (h t * weight z t) := integral_congr_ae <|
      Eventually.of_forall (fun t => by ring)
    _ = _ := integral_const_mul (-z) (fun t => h t * weight z t)
  have hneg : -z * laplace h z = -laplace (deriv h) z := heq.symm.trans hparts
  exact neg_injective (by simpa only [neg_mul] using hneg.symm)

theorem laplace_deflate {h : Signal} (hs : ContDiff ℝ ∞ h) (hc : HasCompactSupport h) (z : ℂ) :
    laplace (deflate h) z = (1 / 4 - z ^ 2) * laplace h z := by
  have hd := (contDiff_infty_iff_deriv.mp hs).2
  have hi := weighted_integrable (contDiff_infty_iff_deriv.mp hd).2.continuous hc.deriv.deriv z
  have hj := weighted_integrable hs.continuous hc z
  have hex : laplace (deflate h) z =
      ∫ t, -(deriv (deriv h) t * weight z t) + h t * weight z t * (4 : ℂ)⁻¹ := by
    apply integral_congr_ae
    filter_upwards with t
    unfold deflate weight
    ring
  calc
    _ = _ := hex
    _ = (∫ t, -(deriv (deriv h) t * weight z t)) +
        ∫ t, h t * weight z t * (4 : ℂ)⁻¹ := integral_add hi.neg (hj.mul_const _)
    _ = -laplace (deriv (deriv h)) z + laplace h z * (4 : ℂ)⁻¹ :=
      congrArg₂ (· + ·) (integral_neg (fun t => deriv (deriv h) t * weight z t))
        (integral_mul_const _ (fun t => h t * weight z t))
    _ = _ := by rw [laplace_deriv hd hc.deriv, laplace_deriv hs hc]; ring

theorem multiplier_deflate {h : Signal} (hs : ContDiff ℝ ∞ h) (hc : HasCompactSupport h)
    (z : ℂ) : multiplier (deflate h) z = (1 / 4 - z ^ 2)^2 * multiplier h z := by
  simp [multiplier, laplace_deflate hs hc]
  ring

private def bump (n : ℕ) : ContDiffBump (0 : ℝ) where
  rIn := (1 / ((n : ℝ) + 1)) / 2
  rOut := 1 / ((n : ℝ) + 1)
  rIn_pos := by positivity
  rIn_lt_rOut := by
    have h : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    linarith

private def probe (n : ℕ) : Signal := fun t => ((bump n).normed volume t : ℂ)

private theorem probe_smooth (n : ℕ) : ContDiff ℝ ∞ (probe n) :=
  Complex.ofRealCLM.contDiff.comp (bump n).contDiff_normed

private theorem probe_compact (n : ℕ) : HasCompactSupport (probe n) :=
  (bump n).hasCompactSupport_normed.comp_left (g := Complex.ofReal) Complex.ofReal_zero

private theorem laplace_probe_tendsto (w : ℂ) :
    Tendsto (fun n => laplace (probe n) w) atTop (𝓝 1) := by
  have hb : Tendsto (fun n => (bump n).rOut) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have he : Continuous (fun t : ℝ => exp (w * t)) := by fun_prop
  simpa [laplace, probe, MeasureTheory.convolution, ContinuousLinearMap.lsmul_apply,
    Complex.real_smul] using
    (ContDiffBump.convolution_tendsto_right_of_continuous (μ := volume) hb he 0)

private theorem deflate_probe_mem (n : ℕ) : deflate (probe n) ∈ tests := by
  apply Submodule.subset_span
  refine ⟨0, probe n, probe_smooth n, probe_compact n, ?_⟩
  funext t
  simp [translate]

private theorem factor_ne_zero {w : ℂ} (hp : w ≠ 1 / 2) (hm : w ≠ -(1 / 2)) :
    1 / 4 - w ^ 2 ≠ 0 := by
  rw [show (1 / 4 - w ^ 2 : ℂ) = -(w - 1 / 2) * (w - -(1 / 2)) by ring]
  exact mul_ne_zero (neg_ne_zero.mpr (sub_ne_zero.mpr hp)) (sub_ne_zero.mpr hm)

/-- Every real Fourier coordinate is attained with nonzero value by some compact test. -/
theorem exists_nonzero_fourier (ξ : ℝ) : ∃ f : tests, fourier f.val ξ ≠ 0 := by
  let w := Complex.I * (ξ : ℂ)
  have hp : w ≠ 1 / 2 := by
    intro h
    have := congrArg Complex.re h
    norm_num [w, Complex.mul_re] at this
  have hm : w ≠ -(1 / 2) := by
    intro h
    have := congrArg Complex.re h
    norm_num [w, Complex.mul_re] at this
  obtain ⟨n, hn⟩ := ((laplace_probe_tendsto w).eventually_ne one_ne_zero).exists
  refine ⟨⟨_, deflate_probe_mem n⟩, ?_⟩
  have hF : laplace (deflate (probe n)) w ≠ 0 := by
    rw [laplace_deflate (probe_smooth n) (probe_compact n)]
    exact mul_ne_zero (factor_ne_zero hp hm) hn
  simpa [laplace, fourier, w] using hF

/-- A detecting test can be chosen from individual generators of the prime-side test space. -/
theorem exists_detecting_test {w : ℂ} (hp : w ≠ 1 / 2) (hm : w ≠ -(1 / 2)) :
    ∃ f : tests, multiplier f.val w ≠ 0 := by
  have hlim : Tendsto (fun n => multiplier (probe n) w) atTop (𝓝 1) := by
    simpa [multiplier] using (((laplace_probe_tendsto w).mul
      (laplace_probe_tendsto (-star w)).star).add
      ((laplace_probe_tendsto (-w)).mul (laplace_probe_tendsto (star w)).star)).div_const (2 : ℂ)
  obtain ⟨n, hn⟩ := (hlim.eventually_ne one_ne_zero).exists
  refine ⟨⟨_, deflate_probe_mem n⟩, ?_⟩
  change multiplier (deflate (probe n)) w ≠ 0
  rw [multiplier_deflate (probe_smooth n) (probe_compact n)]
  apply mul_ne_zero _ hn
  exact pow_ne_zero _ (factor_ne_zero hp hm)

/-- The contour-transfer input excludes an off-axis xi root, using an
individual compact test selected independently of the zero set. -/
theorem centeredXi_root_on_axis (h : WindowTransfer) {w : ℂ} (hw : centeredXi w = 0) :
    w.re = 0 := by
  by_contra hoff
  have hp : w ≠ 1 / 2 := by rintro rfl; norm_num [centeredXi] at hw
  have hm : w ≠ -(1 / 2) := by rintro rfl; norm_num [centeredXi] at hw
  obtain ⟨f, hf⟩ := exists_detecting_test hp hm
  exact hf (multiplier_zero_off_axis h f hw hoff)

end HilbertPolya.Weil
