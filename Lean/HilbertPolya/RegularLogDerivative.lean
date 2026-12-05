import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.CanonicalDecomposition
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

noncomputable section
open Complex Filter Metric Set
open scoped Topology
namespace HilbertPolya.Weil

/-- A zero-free disk has a normalized analytic logarithm, obtained by
integrating the actual logarithmic derivative. -/
private theorem normalized_disk_log {H : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (hH : DifferentiableOn ℂ H (ball 0 R)) (hn : ∀ z ∈ ball 0 R, H z ≠ 0) :
    ∃ g : ℂ → ℂ, g 0 = 0 ∧ (∀ z ∈ ball 0 R, HasDerivAt g (logDeriv H z) z) ∧
      ∀ z ∈ ball 0 R, H z = exp (g z) * H 0 := by
  have hd : DifferentiableOn ℂ (logDeriv H) (ball 0 R) :=
    (hH.deriv isOpen_ball).div hH hn
  obtain ⟨g,h₀,hg⟩ := hd.isExactOn_ball.with_val_at 0 0
  refine ⟨g,h₀,hg,?_⟩
  let F := fun z => H z * exp (-g z)
  have hF (z : ℂ) (hz : z ∈ ball 0 R) : HasDerivAt F 0 z := by
    have dH := (hH.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    convert! dH.mul (hg z hz).neg.cexp using 1
    rw [logDeriv_apply]
    field_simp [hn z hz]
    <;> ring
  have hc (z : ℂ) (hz : z ∈ ball 0 R) : F z = F 0 :=
    isOpen_ball.is_const_of_deriv_eq_zero (convex_ball 0 R).isPreconnected
      (fun w hw => (hF w hw).differentiableAt.differentiableWithinAt) (fun w hw => (hF w hw).deriv)
      hz (mem_ball_self hR)
  intro z hz
  have he := hc z hz
  simp only [F,h₀,neg_zero,Complex.exp_zero,mul_one,Complex.exp_neg] at he
  calc H z = exp (g z) * (H z * (exp (g z))⁻¹) := by field_simp
       _ = _ := by rw [he]; simp

/-- A boundary upper bound and one center lower bound control the logarithmic
derivative throughout every smaller disk. Zeros are excluded only for this
holomorphic factor inside the stated disk. -/
theorem logDeriv_bound_on_disk {H : ℂ → ℂ} {r R b B : ℝ}
    (hr : 0 ≤ r) (hrR : r < R) (hB : b < B) (hH : DiffContOnCl ℂ H (ball 0 R))
    (hn : ∀ z ∈ ball 0 R, H z ≠ 0) (hupper : ∀ z ∈ sphere 0 R, ‖H z‖ ≤ Real.exp B)
    (hlower : Real.exp b ≤ ‖H 0‖) {z : ℂ} (hz : ‖z‖ ≤ r) :
    ‖logDeriv H z‖ ≤ 8*R*(B-b)/(R-r)^2 := by
  have hR := lt_of_le_of_lt hr hrR
  obtain ⟨g,hg₀,hg,he⟩ := normalized_disk_log hR hH.differentiableOn hn
  have dg : DifferentiableOn ℂ g (ball 0 R) := fun w hw => (hg w hw).differentiableAt.differentiableWithinAt
  have hre : MapsTo g (ball 0 R) {w : ℂ | w.re ≤ B-b} := by
    intro w hw
    have hb := Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hH
      (by simpa only [frontier_ball _ hR.ne'] using hupper) (subset_closure hw)
    have hE : Real.exp (g w).re * ‖H 0‖ = ‖H w‖ := by rw [he w hw,norm_mul,Complex.norm_exp]
    change (g w).re ≤ B-b
    apply Real.exp_le_exp.mp
    rw [Real.exp_sub,le_div_iff₀ (Real.exp_pos _)]
    exact (mul_le_mul_of_nonneg_left hlower (Real.exp_pos _).le).trans (hE.le.trans hb)
  let d := (R-r)/2
  have hd : 0 < d := by dsimp [d]; linarith
  have hinner (w : ℂ) (hw : w ∈ closedBall z d) : ‖w‖ ≤ r+d := by
    have hh : ‖w-z‖ ≤ d := by simpa [mem_closedBall,dist_eq_norm] using hw
    have he := norm_sub_le w z
    calc ‖w‖ = ‖(w-z)+z‖ := by rw [sub_add_cancel]
         _ ≤ ‖w-z‖+‖z‖ := norm_add_le _ _
         _ ≤ _ := by linarith
  have hsub : closedBall z d ⊆ ball (0:ℂ) R := by
    intro w hw
    apply mem_ball_zero_iff.mpr
    have hh := hinner w hw
    dsimp [d] at hh
    linarith
  have hbc (w : ℂ) (hw : w ∈ sphere z d) : ‖g w‖ ≤ 2*(B-b)*R/d := by
    have hwc : w ∈ closedBall z d := sphere_subset_closedBall hw
    have hh := hinner w hwc
    have hwr := mem_ball_zero_iff.mp (hsub hwc)
    have hc : d ≤ R-‖w‖ := by dsimp [d] at hh ⊢; linarith
    apply (Complex.borelCaratheodory_zero (sub_pos.mpr hB) dg hre hR (hsub hwc) hg₀).trans
    exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hwr.le (by linarith)) hd hc
  have hC := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hd (dg.diffContOnCl_ball hsub) hbc
  rw [(hg z (mem_ball_zero_iff.mpr (hz.trans_lt hrR))).deriv] at hC
  calc _ ≤ (2*(B-b)*R/d)/d := hC
       _ = _ := by dsimp [d]; field_simp; ring

open MeromorphicOn in
/-- For an analytic function and a circle free of zeros, the extended
canonical factor has the same boundary modulus and a center value at least
as large in modulus. Thus the original function supplies both size inputs. -/
theorem canonical_regular_factor_bounds {f g : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (D : Complex.ECanonicalDecomp f g R) (hf : AnalyticOnNhd ℂ f (closedBall 0 R))
    (hc : f 0 ≠ 0) (hs : ∀ z ∈ sphere 0 R, f z ≠ 0) :
    (∀ z ∈ sphere 0 R, ‖g z‖ = ‖f z‖) ∧ ‖f 0‖ ≤ ‖g 0‖ := by
  have hb := hf.mono (ball_subset_closedBall : ball (0:ℂ) R ⊆ closedBall 0 R)
  have hsf := hf.mono (sphere_subset_closedBall : sphere (0:ℂ) R ⊆ closedBall 0 R)
  have hzero : (0 : ℂ) ∈ ball 0 R := mem_ball_self hR
  have hds (i : ℂ) : divisor f (sphere 0 R) i = 0 := by
    by_cases hi : i ∈ sphere 0 R
    · rw [divisor_apply hsf.meromorphicOn hi,
        (hsf i hi).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr (hs i hi)]
      rfl
    · exact Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hi
  have hlog (z : ℂ) (hz : z ∈ closedBall 0 R) (hfn : f z ≠ 0) :
      Real.log ‖g z‖ = (∑ᶠ i : ℂ, (divisor f (ball 0 R) i : ℝ) *
          Real.log ‖Complex.canonicalFactor R i z‖) + Real.log ‖f z‖ := by
    have ho := (hf z hz).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr hfn
    simpa only [hds,Int.cast_zero,zero_mul,finsum_zero,sub_zero,
      (hf z hz).meromorphicTrailingCoeffAt_of_ne_zero hfn] using D.log_norm_eq hz ho hR
  constructor
  · intro z hz
    have hterm (i : ℂ) : (divisor f (ball 0 R) i : ℝ) * Real.log ‖Complex.canonicalFactor R i z‖ = 0 := by
      by_cases hi : i ∈ ball 0 R
      · simp [Complex.norm_canonicalFactor_eval_circle_eq_one hi hz]
      · simp [Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hi]
    have hh := hlog z (sphere_subset_closedBall hz) (hs z hz)
    simp only [hterm,finsum_zero,zero_add] at hh
    have hgpos := norm_pos_iff.mpr (D.ne_zero z (sphere_subset_closedBall hz))
    have hfpos := norm_pos_iff.mpr (hs z hz)
    exact (Real.strictMonoOn_log.injOn hgpos hfpos hh)
  · have hdz : divisor f (ball 0 R) 0 = 0 := by
      rw [divisor_apply hb.meromorphicOn hzero,(hb 0 hzero).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr hc]
      rfl
    have hterm (i : ℂ) : 0 ≤ (divisor f (ball 0 R) i : ℝ) * Real.log ‖Complex.canonicalFactor R i 0‖ := by
      by_cases hi : i ∈ ball 0 R
      · by_cases hi₀ : i = 0
        · simp [hi₀,hdz]
        have hip := norm_pos_iff.mpr hi₀
        have hiR := mem_ball_zero_iff.mp hi
        apply mul_nonneg (by exact_mod_cast hb.divisor_nonneg i) (Real.log_nonneg ?_)
        simp only [Complex.canonicalFactor_apply,mul_zero,sub_zero,zero_sub,norm_div,norm_pow,norm_mul,
          Complex.norm_real,Real.norm_eq_abs,abs_of_pos hR,norm_neg]
        rw [le_div_iff₀ (mul_pos hR hip)]
        nlinarith [mul_le_mul_of_nonneg_left hiR.le hR.le]
      · simp [Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hi]
    apply (Real.log_le_log_iff (norm_pos_iff.mpr hc)
      (norm_pos_iff.mpr (D.ne_zero 0 (ball_subset_closedBall hzero)))).mp
    rw [hlog 0 (ball_subset_closedBall hzero) hc]
    exact le_add_of_nonneg_left (finsum_nonneg hterm)

/-- The regular part in the canonical decomposition is controlled entirely
by the boundary supremum of the original function and its center anchor. -/
theorem canonical_regular_logDeriv_bound {f g : ℂ → ℂ} {r R b B : ℝ}
    (hr : 0 ≤ r) (hrR : r < R) (hB : b < B) (D : Complex.ECanonicalDecomp f g R)
    (hf : AnalyticOnNhd ℂ f (closedBall 0 R)) (hs : ∀ z ∈ sphere 0 R, f z ≠ 0)
    (hupper : ∀ z ∈ sphere 0 R, ‖f z‖ ≤ Real.exp B) (hlower : Real.exp b ≤ ‖f 0‖)
    {z : ℂ} (hz : ‖z‖ ≤ r) : ‖logDeriv g z‖ ≤ 8*R*(B-b)/(R-r)^2 := by
  have hc := norm_pos_iff.mp ((Real.exp_pos b).trans_le hlower)
  obtain ⟨hcircle,hcenter⟩ := canonical_regular_factor_bounds (hr.trans_lt hrR) D hf hc hs
  exact logDeriv_bound_on_disk hr hrR hB (D.analyticOnNhd.differentiableOn.diffContOnCl_ball Subset.rfl)
    (fun w hw => D.ne_zero w (ball_subset_closedBall hw)) (fun w hw => (hcircle w hw).le.trans (hupper w hw))
    (hlower.trans hcenter) hz

end HilbertPolya.Weil
