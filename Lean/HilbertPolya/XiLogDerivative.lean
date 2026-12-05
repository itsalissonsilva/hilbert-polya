import HilbertPolya.WeilTransfer
import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
import Mathlib.NumberTheory.LSeries.Dirichlet

noncomputable section
open Complex Filter
open scoped Topology
namespace HilbertPolya.Weil

private def piParameter : ℂ := (Real.log Real.pi : ℝ)

private def xiProduct (s : ℂ) : ℂ :=
  s*(s-1)*exp (piParameter*(-s/2))*Gamma (s/2)*riemannZeta s/2

private lemma centeredXi_product {z : ℂ} (hz : 1/2 < z.re) :
    centeredXi z = xiProduct (z+1/2) := by
  let s := z+1/2
  have h : 1 < s.re := by dsimp [s]; norm_num; linarith
  have h₀ : s ≠ 0 := by rintro e; rw [e] at h; norm_num at h
  have h₁ : s ≠ 1 := by rintro e; rw [e] at h; norm_num at h
  have hΓ := Gammaℝ_ne_zero_of_re_pos (zero_lt_one.trans h)
  have hγ : Gammaℝ s = exp (piParameter*(-s/2))*Gamma (s/2) := by
    rw [Gammaℝ_def,cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero),
      ← Complex.ofReal_log Real.pi_pos.le] <;> rfl
  have hζ := (eq_div_iff hΓ).mp (riemannZeta_def_of_ne_zero h₀)
  have hp : 2*centeredXi z = s*(s-1)*completedRiemannZeta s := by
    rw [completedRiemannZeta_eq]
    unfold centeredXi
    dsimp only
    rw [show 1/2+z=s by dsimp [s]; ring]
    field_simp [h₀, sub_ne_zero.mpr h₁.symm] <;> ring
  rw [← hζ,hγ] at hp
  change centeredXi z = s*(s-1)*exp (piParameter*(-s/2))*Gamma (s/2)*riemannZeta s/2
  linear_combination hp/2

private lemma deriv_product_factors {f g : ℂ → ℂ} {s a b : ℂ}
    (hf : HasDerivAt f (f s*a) s) (hg : HasDerivAt g (g s*b) s) :
    HasDerivAt (fun t => f t*g t) ((f s*g s)*(a+b)) s := by
  convert hf.mul hg using 1 <;> ring

private lemma xiProduct_derivative {s : ℂ} (hs : 1 < s.re) :
    HasDerivAt xiProduct (xiProduct s * (1/s+1/(s-1)+(digamma (s/2)-piParameter)/2+
        deriv riemannZeta s / riemannZeta s)) s := by
  have h₀ : s ≠ 0 := by rintro e; rw [e] at hs; norm_num at hs
  have h₁ : s ≠ 1 := by rintro e; rw [e] at hs; norm_num at hs
  have hs' : 0 < (s/2).re := by rw [Complex.div_ofNat_re]; linarith
  have hhalf : HasDerivAt (fun t : ℂ => t/2) (1/2) s := (hasDerivAt_id' s).div_const 2
  have hlinear₀ : HasDerivAt (fun t : ℂ => t) (s*(1/s)) s := by simpa [h₀] using hasDerivAt_id' s
  have hlinear₁ : HasDerivAt (fun t : ℂ => t-1) ((s-1)*(1/(s-1))) s := by
    simpa [sub_ne_zero.mpr h₁] using (hasDerivAt_id' s).sub_const 1
  have hpi : HasDerivAt (fun t : ℂ => exp (piParameter*(-t/2)))
      (exp (piParameter*(-s/2))*(-piParameter/2)) s := by
    convert (((hasDerivAt_id' s).neg.div_const 2).const_mul piParameter).cexp using 1 <;>
      simp only [Pi.neg_apply] <;> ring
  have hΓne := Gamma_ne_zero_of_re_pos hs'
  have hΓ := (differentiableAt_Gamma (s/2) (fun n hn => by
    rw [hn] at hs'; simp at hs'; exact (Nat.cast_nonneg (α := ℝ) n).not_gt hs')).hasDerivAt.comp s hhalf
  change HasDerivAt (fun t : ℂ => Gamma (t/2)) (deriv Gamma (s/2)*(1/2)) s at hΓ
  have hgamma : HasDerivAt (fun t : ℂ => Gamma (t/2)) (Gamma (s/2)*(digamma (s/2)/2)) s := by
    unfold digamma
    rw [logDeriv_apply]
    convert hΓ using 1 <;> field_simp [hΓne] <;> ring
  have hζ := riemannZeta_ne_zero_of_one_lt_re hs
  have hzeta : HasDerivAt riemannZeta (riemannZeta s*(deriv riemannZeta s/riemannZeta s)) s := by
    rw [show riemannZeta s*(deriv riemannZeta s/riemannZeta s) = deriv riemannZeta s by field_simp [hζ]]
    exact (differentiableAt_riemannZeta h₁).hasDerivAt
  have hP := (deriv_product_factors (deriv_product_factors
    (deriv_product_factors (deriv_product_factors hlinear₀ hlinear₁) hpi) hgamma) hzeta).div_const 2
  unfold xiProduct
  convert hP using 1 <;> ring

/-- The logarithmic derivative of the actual completed centered xi in the
Euler half-plane, with the half-gamma symbol in causal normalization. -/
theorem centeredXi_euler_derivative {z : ℂ} (hz : 1/2 < z.re) :
    deriv centeredXi z = centeredXi z *
      (1/(z+1/2) + 1/(z-1/2) + (digamma (1/4+z/2)-(Real.log Real.pi : ℝ))/2 +
        deriv riemannZeta (z+1/2) / riemannZeta (z+1/2)) := by
  have hre : 1 < (z+1/2).re := by norm_num; linarith
  have he : centeredXi =ᶠ[𝓝 z] fun t => xiProduct (t+1/2) := by
    filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds hz] with t ht
    exact centeredXi_product ht
  have hd := ((xiProduct_derivative hre).comp z ((hasDerivAt_id' z).add_const (1/2))).deriv
  rw [he.deriv_eq,show (fun t : ℂ => xiProduct (t+1/2)) = xiProduct ∘ (fun t : ℂ => t+1/2) from rfl,
    hd, mul_one, ← centeredXi_product hz]
  unfold piParameter
  rw [show z+1/2-1 = z-1/2 by ring,show (z+1/2)/2 = 1/4+z/2 by ring]

end HilbertPolya.Weil
