import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.Linarith

noncomputable section
open Complex
namespace HilbertPolya.Weil.GammaEuler

private lemma shifted_ne {s : ℂ} (hs : 0 < s.re) (k : ℕ) : s+(k:ℂ) ≠ 0 := by
  intro h
  have e := congrArg Complex.re h
  simp at e
  linarith [Nat.cast_nonneg (α := ℝ) k]

private lemma prod_ne {s : ℂ} (hs : 0 < s.re) (n : ℕ) :
    ∏ k ∈ Finset.range (n+1), (s+(k:ℂ)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ => shifted_ne hs k

private lemma prod_diff (n : ℕ) (s : ℂ) :
    DifferentiableAt ℂ (fun u : ℂ => ∏ k ∈ Finset.range (n+1), (u+(k:ℂ))) s := by fun_prop

theorem gammaSeq_differentiable {n : ℕ} (hn : n ≠ 0) {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ (fun u : ℂ => GammaSeq u n) s := by
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  haveI : NeZero (n:ℂ) := ⟨hn'⟩
  exact ((differentiableAt_const_cpow_of_neZero (n:ℂ) s).mul_const _).div
    (prod_diff n s) (prod_ne hs n)

/-- The logarithmic derivative of each finite Euler approximant is the
finite harmonic expression, before taking a complex-analytic limit. -/
theorem gammaSeq_log {n : ℕ} (hn : n ≠ 0) {s : ℂ} (hs : 0 < s.re) :
    logDeriv (fun u => GammaSeq u n) s =
      (Real.log n : ℝ) - ∑ k ∈ Finset.range (n+1), 1/(s+(k:ℂ)) := by
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  have hfac : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have hpow := (hasStrictDerivAt_const_cpow (x := (n:ℂ)) (y := s) (.inl hn')).hasDerivAt.differentiableAt
  have h num := @shifted_ne s hs num
  unfold GammaSeq
  rw [logDeriv_fun_div (f := fun u : ℂ => (n:ℂ)^u*(n.factorial:ℂ))
      (g := fun u : ℂ => ∏ k ∈ Finset.range (n+1), (u+(k:ℂ))) s
      (mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (.inl hn')) hfac) (prod_ne hs n)
      (hpow.mul_const _) (prod_diff n s),
    logDeriv_mul_const _ _ hfac,Complex.logDeriv_const_cpow hn',
    logDeriv_fun_prod (s := Finset.range (n+1)) (x := s) (f := fun (k : ℕ) (u : ℂ) => u+(k:ℂ)) (fun k _ => h k)
      (fun k _ => differentiableAt_id.add_const (k:ℂ))]
  congr 1
  · simpa using (Complex.natCast_log n).symm
  · apply Finset.sum_congr rfl
    intro k _
    rw [logDeriv_apply,((hasDerivAt_id' s).add_const (k:ℂ)).deriv]

end HilbertPolya.Weil.GammaEuler
