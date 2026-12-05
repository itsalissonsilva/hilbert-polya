import HilbertPolya.PrimeCutoff
import Mathlib.Analysis.SpecialFunctions.Exp

/-! The crossing estimate from (7) to (8) in Log 55. -/
noncomputable section
open Filter MeasureTheory Complex
open scoped Topology

namespace HilbertPolya.Weil
namespace CutoffEstimate

/-- The even arithmetic theta series with the normalization of Log 51. -/
def theta (t : ℝ) : ℝ := ∑' m : ℕ,
  let y := Real.pi * ((m : ℝ) + 1)^2 * Real.exp (2 * |t|)
  Real.exp (|t| / 2) * (4*y^2 - 6*y) * Real.exp (-y)

def causalKernel (f : tests) (t : ℝ) : ℝ :=
  ∫ u in Set.Ici (0 : ℝ), theta (t-u) * primeCorrelation f u

def quadrant : Set (ℝ × ℝ) := Set.Ici 0 ×ˢ Set.Ici 0

def momentDensity (b : ℝ) (p : ℝ × ℝ) : ℝ :=
  |theta (p.1 + p.2)| * Real.exp (b*p.1 + 502*p.2)

def sample (f : tests) (z : ℂ) (u t : ℝ) : ℂ :=
  (primeCorrelation f u : ℂ) * Complex.exp (-z * t)

/-- In the first crossing u=U-s and t=U+r; in the second u=U+s and t=U-r. -/
def crossings (f : tests) (U : ℝ) (z : ℂ) (p : ℝ × ℝ) : ℂ :=
  (theta (p.1 + p.2) : ℂ) *
    ((if p.2 ≤ U then sample f z (U-p.2) (U+p.1) else 0) -
      sample f z (U+p.2) (U-p.1))

def discarded (f : tests) (U : ℝ) (z : ℂ) (t : ℝ) : ℂ :=
  if U < t then (causalKernel f t : ℂ) * Complex.exp (-z * t) else 0

private theorem sample_bound (f : tests) {δ b C U r s u t : ℝ} {z : ℂ}
    (hδ : 0 < δ) (hz : δ ≤ z.re ∧ z.re ≤ b) (hC : 0 ≤ C)
    (hU : 0 ≤ U) (hr : 0 ≤ r) (hs : 0 ≤ s) (hu : 0 ≤ u)
    (hus : |u-U| ≤ s) (htr : |t-U| ≤ r)
    (hglobal : ∀ u : ℝ, 0 ≤ u → |primeCorrelation f u| ≤ C * Real.exp (2*u))
    (hwindow : ∀ u ∈ Set.Icc (120/121*U) (122/121*U),
      |primeCorrelation f u| ≤ C * Real.exp (δ/4*u)) :
    ‖sample f z u t‖ ≤ C * Real.exp (-(δ/2*U)) * Real.exp (b*r+502*s) := by
  obtain ⟨hu₁, hu₂⟩ := abs_le.mp hus
  obtain ⟨ht₁, ht₂⟩ := abs_le.mp htr
  have hc : |primeCorrelation f u| ≤ C * Real.exp (δ/2*U+502*s) := by
    by_cases hnear : s ≤ U/250
    · apply (hwindow u ⟨by linarith, by linarith⟩).trans
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC
      nlinarith [mul_nonneg hδ.le (show 0 ≤ 2*U-u by linarith)]
    · apply (hglobal u hu).trans
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC
      nlinarith [mul_nonneg hδ.le hU]
  have ht : -z.re*t ≤ -δ*U + b*r := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hz.1) hU, mul_nonneg (sub_nonneg.mpr hz.2) hr,
      mul_nonneg (hδ.le.trans hz.1) (show 0 ≤ t-U+r by linarith)]
  simp only [sample, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp,
    Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  calc
    _ ≤ (C * Real.exp (δ/2*U+502*s)) * Real.exp (-δ*U+b*r) :=
      mul_le_mul hc (Real.exp_le_exp.mpr ht) (Real.exp_pos _).le (by positivity)
    _ = _ := by
      rw [mul_assoc, ← Real.exp_add, mul_assoc, ← Real.exp_add]
      congr 2
      ring

/-- For U=121Y/100 the local interval is exactly [6Y/5,61Y/50].
The hypotheses isolate the correlation estimate (6), global growth, a single
positive theta moment, the causal L¹ tail, and the signed crossing identity.
The conclusion holds uniformly on the entire prescribed set, hence locally
uniformly too. The good sequence may depend on that set. -/
theorem converges (f : tests) (E₀ : ℂ → ℂ) (D : Set ℂ) (U : ℕ → ℝ)
    {δ b C : ℝ} (hδ : 0 < δ) (hD : ∀ z ∈ D, δ ≤ z.re ∧ z.re ≤ b) (hC : 0 ≤ C)
    (hU : ∀ n, 0 ≤ U n) (htop : Tendsto U atTop atTop)
    (hglobal : ∀ u : ℝ, 0 ≤ u → |primeCorrelation f u| ≤ C * Real.exp (2*u))
    (hwindow : ∀ n, ∀ u ∈ Set.Icc (120/121*U n) (122/121*U n),
      |primeCorrelation f u| ≤ C * Real.exp (δ/4*u))
    (hθ : IntegrableOn (momentDensity b) quadrant)
    (hK : IntegrableOn (fun t => |causalKernel f t|) (Set.Ici 0))
    (hsigned : ∀ n, ∀ z ∈ D,
      (centeredXi * primeCutoff f (U n)) z - (multiplier f.val * deriv centeredXi + centeredXi * E₀) z =
      (∫ p in quadrant, crossings f (U n) z p) - ∫ t in Set.Ici 0, discarded f (U n) z t) :
    (∃ A : ℝ, ∀ n, ∀ z ∈ D, ‖(centeredXi * primeCutoff f (U n)) z -
      (multiplier f.val * deriv centeredXi + centeredXi * E₀) z‖ ≤ A * Real.exp (-(δ/2*U n))) ∧
    TendstoLocallyUniformlyOn (fun n => centeredXi * primeCutoff f (U n))
      (multiplier f.val * deriv centeredXi + centeredXi * E₀) atTop D := by
  let A := 2*C * (∫ p in quadrant, momentDensity b p) + ∫ t in Set.Ici 0, |causalKernel f t|
  have estimate (n : ℕ) (z : ℂ) (hz : z ∈ D) :
      ‖(centeredXi * primeCutoff f (U n)) z - (multiplier f.val * deriv centeredXi + centeredXi * E₀) z‖ ≤
        A * Real.exp (-(δ/2*U n)) := by
    let d := Real.exp (-(δ/2*U n))
    have hd : 0 ≤ d := (Real.exp_pos _).le
    have hc : ‖∫ p in quadrant, crossings f (U n) z p‖ ≤ (2*C*d) * ∫ p in quadrant, momentDensity b p := by
      rw [← integral_const_mul]
      apply norm_integral_le_of_norm_le (hθ.const_mul (2*C*d))
      filter_upwards [ae_restrict_mem (measurableSet_Ici.prod measurableSet_Ici :
        MeasurableSet quadrant)] with p hp
      obtain ⟨hr, hs⟩ : 0 ≤ p.1 ∧ 0 ≤ p.2 := hp
      let W := C*d*Real.exp (b*p.1+502*p.2)
      have hW : 0 ≤ W := by dsimp [W]; positivity
      have h1 : ‖if p.2 ≤ U n then sample f z (U n-p.2) (U n+p.1) else 0‖ ≤ W := by
        split_ifs with h
        · apply sample_bound f hδ (hD z hz) hC (hU n) hr hs (sub_nonneg.mpr h) _ _ hglobal (hwindow n)
          · rw [sub_sub_cancel_left, abs_neg, abs_of_nonneg hs]
          · rw [add_sub_cancel_left, abs_of_nonneg hr]
        · simpa using hW
      have h2 : ‖sample f z (U n+p.2) (U n-p.1)‖ ≤ W := by
        apply sample_bound f hδ (hD z hz) hC (hU n) hr hs (add_nonneg (hU n) hs) _ _ hglobal (hwindow n)
        · rw [add_sub_cancel_left, abs_of_nonneg hs]
        · rw [sub_sub_cancel_left, abs_neg, abs_of_nonneg hr]
      rw [crossings, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      calc
        _ ≤ |theta (p.1+p.2)| * (W+W) :=
          mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add h1 h2)) (abs_nonneg _)
        _ = _ := by dsimp [momentDensity, W]; ring
    have hk : ‖∫ t in Set.Ici 0, discarded f (U n) z t‖ ≤ d * ∫ t in Set.Ici 0, |causalKernel f t| := by
      rw [← integral_const_mul]
      apply norm_integral_le_of_norm_le (hK.const_mul d)
      filter_upwards with t
      unfold discarded
      split_ifs with h
      · simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp, Complex.mul_re,
          Complex.neg_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
        rw [mul_comm d]
        apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (abs_nonneg _)
        nlinarith [mul_nonneg (hδ.le.trans (hD z hz).1) (sub_nonneg.mpr h.le),
          mul_nonneg (sub_nonneg.mpr (hD z hz).1) (hU n), mul_nonneg hδ.le (hU n)]
      · simp only [norm_zero]
        exact mul_nonneg hd (abs_nonneg _)
    rw [hsigned n z hz]
    calc
      _ ≤ _ := (norm_sub_le _ _).trans (add_le_add hc hk)
      _ = _ := by dsimp [A, d]; ring
  refine ⟨⟨A, estimate⟩, TendstoUniformlyOn.tendstoLocallyUniformlyOn ?_⟩
  have he := Real.tendsto_exp_neg_atTop_nhds_zero.comp (htop.const_mul_atTop (by linarith : 0 < δ/2))
  have ha : Tendsto (fun n => A * Real.exp (-(δ/2 * U n))) atTop (𝓝 0) := by
    simpa using he.const_mul A
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [ha.eventually_lt_const hε] with n hn
  intro z hz
  rw [dist_comm, dist_eq_norm]
  exact (estimate n z hz).trans_lt hn

end CutoffEstimate
end HilbertPolya.Weil
