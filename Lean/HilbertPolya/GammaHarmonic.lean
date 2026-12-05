import HilbertPolya.GammaEulerUniform
import HilbertPolya.GammaEulerLog
import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma

noncomputable section
open Complex Filter Set
open scoped Topology
namespace HilbertPolya.Weil.GammaEuler

/-- Euler's harmonic limit for the actual digamma function. Its statement
is the causal gamma hypothesis of the prime-side cutoff construction. -/
theorem harmonic_limit (s : ℂ) (hs : 0 < s.re) :
    Tendsto (fun n : ℕ => (Real.log n : ℝ) - ∑ k ∈ Finset.range (n+1), 1/(s+(k:ℂ)))
      atTop (𝓝 (digamma s)) := by
  let a := s.re/2
  let b := s.re+1
  let U := {w : ℂ | a < w.re ∧ w.re < b}
  have hU : IsOpen U := (isOpen_lt continuous_const continuous_re).inter
    (isOpen_lt continuous_re continuous_const)
  have ha : 0 < a := by dsimp [a]; positivity
  have hsu : s ∈ U := by change s.re/2 < s.re ∧ s.re < s.re+1; constructor <;> linarith
  have hloc : TendstoLocallyUniformlyOn (fun n w => GammaSeq w n) Gamma atTop U :=
    (gammaSeq_uniform_strip (b := b) ha).tendstoLocallyUniformlyOn
  have hd : ∀ᶠ n : ℕ in atTop, DifferentiableOn ℂ (fun w => GammaSeq w n) U := by
    filter_upwards [eventually_ne_atTop 0] with n hn w hw
    exact (gammaSeq_differentiable hn (ha.trans hw.1)).differentiableWithinAt
  apply (Complex.logDeriv_tendsto hU hsu hloc hd (Gamma_ne_zero_of_re_pos hs)).congr'
  filter_upwards [eventually_ne_atTop 0] with n hn
  exact gammaSeq_log hn hs

end HilbertPolya.Weil.GammaEuler
