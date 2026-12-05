import HilbertPolya.WeilTransfer
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

noncomputable section
open Filter MeasureTheory
namespace HilbertPolya.Weil

/-- Real even part of the mixed translation correlation, in the convention
that the first variable of the prime form is conjugate-linear. -/
def primeCorrelation (f : tests) (t : ℝ) : ℝ := (form (translate t f.val) f.val).re

def primeCutoff (f : tests) (T : ℝ) (z : ℂ) : ℂ :=
  ∫ t in (0 : ℝ)..T, (primeCorrelation f t : ℂ) * Complex.exp (-z * t)

/-- The arithmetic statement with the actual cutoff functions. A single
entire correction belongs to each test; the cutoff sequence can depend on
the open disk in the right half-plane. -/
def PrimeCutoffTransfer : Prop := ∀ f : tests,
  ∃ E₀ : ℂ → ℂ, Differentiable ℂ E₀ ∧ ∀ w : ℂ, 0 < w.re →
    AnalyticAt ℂ (multiplier f.val) w ∧ ∃ (U : Set ℂ) (T : ℕ → ℝ),
      IsOpen U ∧ w ∈ U ∧ U ⊆ {z | 0 < z.re} ∧ Tendsto T atTop atTop ∧
      (∀ n, Differentiable ℂ (primeCutoff f (T n))) ∧
      TendstoLocallyUniformlyOn (fun n => centeredXi * primeCutoff f (T n))
        (multiplier f.val * deriv centeredXi + centeredXi * E₀) atTop U

theorem windowTransfer_of_primeCutoff (hc : PrimeCutoffTransfer) : WindowTransfer := by
  intro f w hw
  obtain ⟨E₀, hE₀, hall⟩ := hc f
  obtain ⟨hJ, U, T, hU, hwU, _, _, hF, hlim⟩ := hall w hw
  exact ⟨hJ, U, (fun n => primeCutoff f (T n)), E₀, hU, hwU, hF, hE₀.analyticAt w, hlim⟩

end HilbertPolya.Weil
