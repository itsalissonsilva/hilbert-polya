import HilbertPolya.PrimeMoment
import HilbertPolya.ZeroDetection
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Real.Pi.Bounds

/-! A finite zero-free disk from the Mellin transform of the original modular
theta function. Positivity allows interpolation between the two reflected
real moments at -1 and 2. -/
noncomputable section
open Complex HurwitzZeta MeasureTheory Set
namespace HilbertPolya.Weil

private abbrev pair := hurwitzEvenFEPair 0
private abbrev ker := pair.f_modif
private def weight (s : ℂ) (x : ℝ) := (x : ℂ) ^ (s/2 - 1) * ker x

private theorem one_le_theta {x : ℝ} (hx : 0 < x) : 1 ≤ evenKernel 0 x := by
  have h := (hasSum_int_evenKernel₀ (0 : ℝ) hx).tsum_eq
  have hn : 0 ≤ ∑' n : ℤ, (if n + (0 : ℝ) = 0 then 0 else
    Real.exp (-Real.pi * (n + (0 : ℝ)) ^ 2 * x)) := tsum_nonneg (fun n => by split <;> positivity)
  rw [h] at hn
  simpa [sub_nonneg] using hn

private theorem ker_pos_real {x : ℝ} (hx : 0 < x) :
    ∃ r : ℝ, 0 ≤ r ∧ ker x = (r : ℂ) := by
  rcases lt_trichotomy x 1 with h | rfl | h
  · let v := x ^ (-(1 / 2 : ℝ))
    have htheta : evenKernel 0 x = v * evenKernel 0 (1/x) := by
      rw [evenKernel_functional_equation, ← evenKernel_eq_cosKernel_of_zero]
      simp [v, Real.rpow_neg hx.le, one_div]
    refine ⟨v * (evenKernel 0 (1/x) - 1),
      mul_nonneg (Real.rpow_nonneg hx.le _) (sub_nonneg.mpr (one_le_theta (one_div_pos.mpr hx))), ?_⟩
    simp [WeakFEPair.f_modif, pair, hurwitzEvenFEPair, Set.indicator_of_notMem,
      not_lt.mpr h.le, hx, h, htheta, v, mul_sub]
  · exact ⟨0, le_rfl, by simp [WeakFEPair.f_modif]⟩
  · exact ⟨evenKernel 0 x - 1, sub_nonneg.mpr (one_le_theta hx), by
      simp [WeakFEPair.f_modif, pair, hurwitzEvenFEPair, h, not_lt.mpr h.le]⟩

private theorem weight_integrable (s : ℂ) : IntegrableOn (weight s) (Ioi 0) :=
  (pair.isStrongFEPair_toStrongFEPair.hasMellin (s / 2)).1

private theorem weight_integral (s : ℂ) :
    (∫ x in Ioi (0 : ℝ), weight s x) = 2 * completedRiemannZeta₀ s := by
  change mellin pair.f_modif (s/2) = 2 * (mellin pair.f_modif (s/2) / 2)
  ring

private theorem real_weight {x : ℝ} (hx : 0 < x) (a : ℝ) :
    (weight a x).re = x ^ (a / 2 - 1) * ‖ker x‖ := by
  obtain ⟨r, hr, he⟩ := ker_pos_real hx
  simp only [weight, he, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr]
  rw [show (a : ℂ) / 2 - 1 = ((a / 2 - 1 : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_cpow hx.le, ← Complex.ofReal_mul, Complex.ofReal_re]

/-- Positivity of the pole-subtracted theta density and the functional
equation bound a whole strip by a single real moment. -/
theorem norm_completedZeta₀_le_real_moment {a : ℝ} (ha : 1/2 < a) {s : ℂ}
    (hlo : 1-a ≤ s.re) (hhi : s.re ≤ a) :
    ‖completedRiemannZeta₀ s‖ ≤ (completedRiemannZeta₀ a).re := by
  let b := 1-a
  let p := (s.re-b)/(a-b)
  have hab : 0 < a-b := by dsimp [b]; linarith
  have hp : 0 ≤ p := div_nonneg (sub_nonneg.mpr hlo) hab.le
  have hq : 0 ≤ 1-p := sub_nonneg.mpr ((div_le_one₀ hab).mpr (by linarith))
  let B (x : ℝ) := p * (weight a x).re + (1-p) * (weight b x).re
  have hI : IntegrableOn B (Ioi 0) :=
    ((weight_integrable a).re.const_mul p).add ((weight_integrable b).re.const_mul (1-p))
  have hbd : ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)), ‖weight s x‖ ≤ B x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    change 0 < x at hx
    have hgm := Real.geom_mean_le_arith_mean2_weighted hp hq
      (p₁ := x ^ (a/2-1)) (p₂ := x ^ (b/2-1))
      (Real.rpow_nonneg hx.le _) (Real.rpow_nonneg hx.le _) (by ring)
    rw [← Real.rpow_mul hx.le, ← Real.rpow_mul hx.le, ← Real.rpow_add hx] at hgm
    have hpa : p * (a-b) = s.re-b := div_mul_cancel₀ _ hab.ne'
    have hex : (a/2-1)*p + (b/2-1)*(1-p) = s.re/2-1 := by linarith only [hpa]
    rw [hex] at hgm
    dsimp only [B]
    rw [real_weight hx a, real_weight hx b]
    simp only [weight, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx,
      Complex.sub_re, Complex.div_ofNat_re, Complex.one_re]
    nlinarith only [mul_le_mul_of_nonneg_right hgm (norm_nonneg (ker x))]
  have h := norm_integral_le_of_norm_le hI hbd
  have href : completedRiemannZeta₀ b = completedRiemannZeta₀ a := by
    simp [b, completedRiemannZeta₀_one_sub]
  have hadd := integral_add ((weight_integrable a).re.const_mul p)
      ((weight_integrable b).re.const_mul (1-p))
  rw [weight_integral, norm_mul, show (∫ x in Ioi (0:ℝ), B x) = _ from hadd] at h
  rw [integral_const_mul, integral_const_mul, integral_re (weight_integrable a),
    integral_re (weight_integrable b), weight_integral, weight_integral, href] at h
  norm_num [Complex.mul_re] at h
  nlinarith

theorem norm_completedZeta₀_le_two {s : ℂ} (hlo : -1 ≤ s.re) (hhi : s.re ≤ 2) :
    ‖completedRiemannZeta₀ s‖ ≤ (completedRiemannZeta₀ 2).re := by
  simpa using norm_completedZeta₀_le_real_moment (a := 2) (by norm_num)
    (s := s) (by linarith) hhi

theorem completedZeta₀_two_value : completedRiemannZeta₀ 2 = (Real.pi : ℂ)/6 - 1/2 := by
  have hg : Gammaℝ 2 = (Real.pi : ℂ)⁻¹ := by
    rw [Gammaℝ_def]
    norm_num [Complex.cpow_neg_one]
  have h := riemannZeta_def_of_ne_zero (s := 2) (by norm_num)
  rw [riemannZeta_two, hg, completedRiemannZeta_eq] at h
  have hπ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_pos.ne'
  field_simp [hπ] at h ⊢
  linear_combination h

/-- The Cauchy disk of Log 55 contains no zero of the pole-regularized
zeta function. The only zero-free input outside the theta estimate is the
classical nonvanishing on Re s ≥ 1. -/
theorem theta_rectangle_zeta_ne_zero (s : ℂ) (hlo : 1/2 ≤ s.re) (hhi : s.re ≤ 1)
    (ht : |s.im| < 6) (h₁ : s ≠ 1) : riemannZeta s ≠ 0 := by
  intro hζ
  have hh := And.intro hlo ht
  have hξ := centeredXi_zero_of_zeta_zero (s := s) ⟨hζ, by
    rintro ⟨n, rfl⟩
    simp [Complex.mul_re, Complex.mul_im] at hh
    linarith [Nat.cast_nonneg (α := ℝ) n], h₁⟩
  have hnorm := norm_completedZeta₀_le_two (s := s) (by linarith [hh.1]) (by linarith)
  rw [completedZeta₀_two_value] at hnorm
  norm_num [Complex.sub_re] at hnorm
  have hann (z : ℂ) (hr : |z.re| ≤ 1) (hi : |z.im| ≤ 6) : ‖z‖ ≤ Real.sqrt 37 := by
    have a := abs_le.mp hr
    have b := abs_le.mp hi
    have hsq := Complex.sq_norm z
    rw [Complex.normSq_apply] at hsq
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 37), Real.sqrt_nonneg 37, norm_nonneg z,
      mul_nonneg (sub_nonneg.mpr a.2) (by linarith : 0 ≤ 1+z.re),
      mul_nonneg (sub_nonneg.mpr b.2) (by linarith : 0 ≤ 6+z.im)]
  have hb := hann s (abs_le.mpr ⟨by linarith [hh.1], by linarith⟩) hh.2.le
  have hc := hann (s-1) (by rw [Complex.sub_re, Complex.one_re, abs_le]; constructor <;> linarith [hh.1])
    (by simpa using hh.2.le)
  have hsmall : ‖s*(s-1)*completedRiemannZeta₀ s‖ < 1 := by
    rw [norm_mul, norm_mul]
    have hprod := mul_le_mul hb hc (norm_nonneg _) (Real.sqrt_nonneg _)
    rw [Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 37)] at hprod
    nlinarith only [mul_le_mul_of_nonneg_right hprod (norm_nonneg (completedRiemannZeta₀ s)),
      hnorm, Real.pi_lt_d2]
  have he : s*(s-1)*completedRiemannZeta₀ s = -1 := by
    unfold centeredXi at hξ
    rw [show (1:ℂ)/2 + (s-1/2) = s by ring] at hξ
    linear_combination 2 * hξ
  simp [he] at hsmall

theorem ramp_disk_zeta₁_ne_zero {s : ℂ} (hs : s ∈ Metric.closedBall 32 momentRate) :
    riemannZeta₁ s ≠ 0 := by
  by_cases h₁ : s = 1
  · simp [h₁]
  intro hz
  have hζ : riemannZeta s = 0 := by rw [riemannZeta_eq_inv_sub_mul h₁, hz, mul_zero]
  by_cases hright : 1 ≤ s.re
  · exact riemannZeta_ne_zero_of_one_le_re hright hζ
  have hh := ramp_disk_low_height hs (le_of_not_ge hright)
  exact theta_rectangle_zeta_ne_zero s hh.1 (le_of_not_ge hright) hh.2 h₁ hζ

end HilbertPolya.Weil
