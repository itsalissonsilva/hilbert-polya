import HilbertPolya.PrimeCausalNull
import HilbertPolya.PrimeJumpTransform

noncomputable section
open Complex Filter MeasureTheory Set
namespace HilbertPolya.Weil.CutoffEstimate

/-- Adding the actual oriented prime powers to an archimedean/pole density
discharges all the causal crossing identities. The only density to construct
here is the archimedean one; the Euler transform is evaluated in the proof. -/
theorem signedWindowData_of_arch_density (f : tests) (hθ : thetaTransform = centeredXi)
    (a : Signal) (hlo : ∃ R : ℝ, ∀ t : ℝ, t < -R → a t = 0)
    (hI : ∀ z : ℂ, 1 < z.re → Integrable (damp a z))
    (harch : ∀ t : ℝ, (((∫ ξ, archTerm (translateTest t f) f ξ).re : ℝ) : ℂ) = a t + a (-t))
    (hM : ∀ z : ℂ, 1 < z.re → centeredXi z * (laplace a z +
      (deriv riemannZeta (z+1/2) / riemannZeta (z+1/2)) * multiplier f.val z) =
      multiplier f.val z * deriv centeredXi z)
    (hw : ∀ ε : ℝ, 0 < ε → ∃ (P : ℝ) (U : ℕ → ℝ), (∀ n, 0 ≤ U n) ∧ Tendsto U atTop atTop ∧
      ∀ n, ∀ u ∈ Icc (120/121*U n) (122/121*U n), |primeCorrelation f u| ≤ P * Real.exp (ε*u)) :
    Nonempty (SignedWindowData f) := by
  let p := primeJumpHalf (fun u => ((correlation f.val f.val u).re : ℂ))
  have hJ (z : ℂ) (hz : 1 < z.re) := laplace_autocorrelation_primeJumpHalf f (z := z) (by linarith)
  have hs (t : ℝ) : (primeCorrelation f t : ℂ) = (a+p) t + (a+p) (-t) := by
    have hp := primeJumpHalf_reflection f t
    change p t + p (-t) = _ at hp
    change (((form (translateTest t f).val f.val).re : ℝ) : ℂ) = _
    rw [form_terms,Complex.sub_re,Complex.ofReal_sub,harch]
    simp only [Pi.add_apply]
    linear_combination -hp
  have hl : ∃ R : ℝ, ∀ t : ℝ, t < -R → (a+p) t = 0 := by
    obtain ⟨R,hR⟩ := hlo
    obtain ⟨S,hS⟩ := primeJumpHalf_lower_support f
    refine ⟨max R S,fun t ht => ?_⟩
    have h₁ : t < -R := by linarith [le_max_left R S]
    have h₂ : t < -S := by linarith [le_max_right R S]
    simp [p,hR t h₁,hS t h₂]
  have hd (z : ℂ) : damp (a+p) z = damp a z + damp p z := by
    funext t; simp [damp,add_mul]
  apply signedWindowData_of_one_sided_density f hθ (a+p) (compact_discrepancy_of_lower_support f _ hl hs)
    (fun z hz => by rw [hd]; exact (hI z hz).add (hJ z hz).1) _ hs hw
  intro z hz
  have hsum : laplace (a+p) z = laplace a z + laplace p z := by
    change (∫ t, damp (a+p) z t) = _
    rw [hd]
    exact integral_add (hI z hz) (hJ z hz).1
  rw [hsum,show laplace p z = _ from (hJ z hz).2]
  exact hM z hz

end HilbertPolya.Weil.CutoffEstimate
