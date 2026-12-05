import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.Complex.CanonicalDecomposition

noncomputable section
open Complex
open scoped ComplexConjugate
namespace HilbertPolya.Weil

/-- On the half-radius disk the reflected pole in the canonical factor
contributes at most 2/R, uniformly even for a zero near the boundary. -/
theorem canonicalFactor_polar_error {R : ℝ} (hR : 0 < R) {w z : ℂ}
    (hw : ‖w‖ ≤ R) (hz : ‖z‖ ≤ R/2) (hne : z ≠ w) :
    ‖logDeriv (canonicalFactor R w) z + 1/(z-w)‖ ≤ 2/R := by
  let A (v : ℂ) := (R:ℂ)^2-conj w*v
  let B (v : ℂ) := (R:ℂ)*(v-w)
  have hprod : ‖conj w*z‖ ≤ R*(R/2) := by
    rw [norm_mul, norm_conj]
    exact mul_le_mul hw hz (norm_nonneg _) hR.le
  have hl : R^2/2 ≤ ‖A z‖ := by
    have h := norm_sub_norm_le ((R:ℂ)^2) (conj w*z)
    rw [norm_pow, norm_real, Real.norm_eq_abs, abs_of_pos hR] at h
    dsimp only [A]
    nlinarith
  have ha : A z ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by positivity) hl)
  have hr : (R:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  have hb : B z ≠ 0 := mul_ne_zero hr (sub_ne_zero.mpr hne)
  have dA : HasDerivAt A (-(conj w)) z := by
    simpa [A] using ((hasDerivAt_id' z).const_mul (conj w)).const_sub ((R:ℂ)^2)
  have dB : HasDerivAt B (R:ℂ) z := by
    simpa [B] using (((hasDerivAt_id' z).sub_const w).const_mul (R:ℂ))
  have hh : logDeriv (canonicalFactor R w) z + 1/(z-w) = -(conj w)/A z := by
    change logDeriv (fun v => A v / B v) z + _ = _
    rw [logDeriv_fun_div z ha hb dA.differentiableAt dB.differentiableAt,
      logDeriv_apply, logDeriv_apply, dA.deriv, dB.deriv]
    dsimp only [B]
    field_simp [ha, hr, sub_ne_zero.mpr hne]
    <;> ring
  rw [hh, norm_div, norm_neg, norm_conj, div_le_div_iff₀ (norm_pos_iff.mpr ha) hR]
  nlinarith [mul_le_mul_of_nonneg_right hw hR.le]

end HilbertPolya.Weil
