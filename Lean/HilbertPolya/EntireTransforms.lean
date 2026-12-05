import HilbertPolya.TestFourier
import HilbertPolya.WeilTransfer
import HilbertPolya.FiniteCutoff

noncomputable section
open Complex Filter MeasureTheory
open scoped Topology
namespace HilbertPolya.Weil

/-- The finite Laplace transform theorem applies on any interval enclosing
the support of the test. -/
theorem differentiable_laplace_compact {f : Signal}
    (hcomp : HasCompactSupport f) : Differentiable ℂ (laplace f) := by
  obtain ⟨S, hS⟩ := hcomp.isBounded.exists_norm_le
  let R := |S| + 1
  have hR : 0 < R := by dsimp [R]; positivity
  have hEq : (fun z : ℂ => ∫ t in -R..R, f t * exp (-z * t)) = laplace f := by
    funext z
    rw [intervalIntegral.integral_of_le (by linarith : -R ≤ R)]
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro t ht
    by_cases h : f t = 0
    · simp [h]
    · exfalso
      apply ht
      have htS := hS t (subset_tsupport _ h)
      rw [Real.norm_eq_abs] at htS
      obtain ⟨hl, hr⟩ := abs_le.mp htS
      change -R < t ∧ t ≤ R
      dsimp [R]
      constructor <;> linarith [le_abs_self S]
  rw [← hEq]
  exact differentiable_finiteLaplace f (-R) R

theorem conj_laplace (f : Signal) (w : ℂ) :
    star (laplace f (star w)) = laplace (fun t => star (f t)) w := by
  unfold laplace
  rw [Complex.star_def, ← integral_conj]
  apply integral_congr_ae
  filter_upwards with t
  simp [Complex.star_def, ← Complex.exp_conj]

/-- Entire evenized autocorrelation multiplier for the actual complex test. -/
theorem differentiable_test_multiplier (f : tests) : Differentiable ℂ (multiplier f.val) := by
  have hc := (test_regular f).2
  have hF := differentiable_laplace_compact hc
  have hbar := differentiable_laplace_compact
    (hc.comp_left (g := fun a : ℂ => star a) (star_zero ℂ))
  have he (w : ℂ) : multiplier f.val w =
      (laplace f.val w * laplace (fun t => star (f.val t)) (-w) +
       laplace f.val (-w) * laplace (fun t => star (f.val t)) w) / 2 := by
    simp only [multiplier, ← star_neg, conj_laplace]
  simp_rw [funext he]
  exact ((hF.mul (hbar.comp differentiable_neg)).add
    ((hF.comp differentiable_neg).mul hbar)).div_const _

end HilbertPolya.Weil
