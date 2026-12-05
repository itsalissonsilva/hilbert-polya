import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Complex.Convex
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Ordinates and multiplicities of zeta zeros

The critical-line zero set is closed and its zeros have positive finite
multiplicity. Both facts are unconditional. The correspondence with all
nontrivial zeros states its arithmetic hypothesis explicitly.
-/

namespace HilbertPolya

noncomputable section

def pointOnLine (t : ℝ) : ℂ := ⟨1 / 2, t⟩

def lineOrdinates : Set ℝ := {t | riemannZeta (pointOnLine t) = 0}

/-- The three conditions in mathlib's definition of `RiemannHypothesis`. -/
def IsNontrivialZetaZero (s : ℂ) : Prop :=
  riemannZeta s = 0 ∧ (¬ ∃ n : ℕ, s = -2 * (n + 1)) ∧ s ≠ 1

def nontrivialOrdinates : Set ℝ :=
  Complex.im '' {s | IsNontrivialZetaZero s}

theorem pointOnLine_ne_one (t : ℝ) : pointOnLine t ≠ 1 := by
  intro h
  have := congrArg Complex.re h
  norm_num [pointOnLine] at this

theorem lineOrdinates_isClosed : IsClosed lineOrdinates := by
  have heq : pointOnLine = fun t : ℝ => ((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I := by
    funext t
    apply Complex.ext <;> simp [pointOnLine]
  have hline : Continuous pointOnLine := by rw [heq]; fun_prop
  have h : Continuous (fun t => riemannZeta (pointOnLine t)) :=
    continuous_iff_continuousAt.mpr fun t =>
      (differentiableAt_riemannZeta (pointOnLine_ne_one t)).continuousAt.comp
        hline.continuousAt
  exact isClosed_eq h continuous_const

theorem isNontrivialZetaZero_pointOnLine {t : ℝ} (ht : t ∈ lineOrdinates) :
    IsNontrivialZetaZero (pointOnLine t) := by
  refine ⟨ht, ?_, pointOnLine_ne_one t⟩
  rintro ⟨n, hn⟩
  have he := congrArg Complex.re hn
  norm_num [pointOnLine, Complex.mul_re] at he
  linarith [Nat.cast_nonneg (α := ℝ) n]

theorem pointOnLine_im_of_rh (hRH : RiemannHypothesis)
    {s : ℂ} (hs : IsNontrivialZetaZero s) : pointOnLine s.im = s :=
  Complex.ext (hRH s hs.1 hs.2.1 hs.2.2).symm rfl

/-- A bijection of zero locations. Multiplicities belong to the weights. -/
def zeroOrdinateEquiv (hRH : RiemannHypothesis) :
    {s : ℂ // IsNontrivialZetaZero s} ≃ lineOrdinates where
  toFun s := ⟨s.val.im, show riemannZeta (pointOnLine s.val.im) = 0 from by
    rw [pointOnLine_im_of_rh hRH s.property]
    exact s.property.1⟩
  invFun t := ⟨pointOnLine t.val, isNontrivialZetaZero_pointOnLine t.property⟩
  left_inv s := Subtype.ext (pointOnLine_im_of_rh hRH s.property)
  right_inv _ := rfl

theorem lineOrdinates_eq_nontrivialOrdinates (hRH : RiemannHypothesis) :
    lineOrdinates = nontrivialOrdinates := by
  ext t
  constructor
  · intro ht
    exact ⟨pointOnLine t, isNontrivialZetaZero_pointOnLine ht, rfl⟩
  · rintro ⟨s, hs, rfl⟩
    exact ((zeroOrdinateEquiv hRH) ⟨s, hs⟩).property

/-- The complex locations retain the real-part information lost by taking ordinates. -/
theorem rh_iff_zero_set_eq_line_image :
    RiemannHypothesis ↔
      {s | IsNontrivialZetaZero s} = pointOnLine '' lineOrdinates := by
  constructor
  · intro hRH
    ext s
    constructor
    · intro hs
      exact ⟨s.im, ((zeroOrdinateEquiv hRH) ⟨s, hs⟩).property,
        pointOnLine_im_of_rh hRH hs⟩
    · rintro ⟨t, ht, rfl⟩
      exact isNontrivialZetaZero_pointOnLine ht
  · intro h s hz htriv h₁
    have hs : s ∈ {z | IsNontrivialZetaZero z} := ⟨hz, htriv, h₁⟩
    rw [h] at hs
    obtain ⟨t, _, rfl⟩ := hs
    rfl

/-- The order of vanishing of zeta in the complex variable. -/
noncomputable def zeroMultiplicity (t : lineOrdinates) : ℕ :=
  analyticOrderNatAt riemannZeta (pointOnLine t)

theorem zeroMultiplicity_pos (t : lineOrdinates) : 0 < zeroMultiplicity t := by
  let U : Set ℂ := {z | z.re < 1}
  have ha : AnalyticOnNhd ℂ riemannZeta U := by
    intro z hz
    apply analyticOn_riemannZeta
    change z ≠ 1
    rintro rfl
    exact (lt_irrefl (1 : ℝ) hz)
  have h₀ : (0 : ℂ) ∈ U := by change (0 : ℂ).re < 1; norm_num
  have ht : pointOnLine t ∈ U := by change (1 / 2 : ℝ) < 1; norm_num
  have hfinite := ha.analyticOrderAt_ne_top_of_isPreconnected
    (convex_halfSpace_re_lt 1).isPreconnected h₀ ht (by
      have hn : riemannZeta 0 ≠ 0 := by rw [riemannZeta_zero]; norm_num
      rw [(ha 0 h₀).analyticOrderAt_eq_zero.mpr hn]
      exact ENat.zero_ne_top)
  apply Nat.pos_of_ne_zero
  intro hzero
  have hcast := Nat.cast_analyticOrderNatAt hfinite
  change analyticOrderNatAt riemannZeta (pointOnLine t) = 0 at hzero
  rw [hzero, Nat.cast_zero] at hcast
  exact ((ha _ ht).analyticOrderAt_ne_zero.mpr t.property) hcast.symm

end

end HilbertPolya
