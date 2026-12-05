import HilbertPolya.EntireTransforms
import HilbertPolya.PoleMoments
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.LogDeriv

/-! The unconditional residue calculation for the Weil test multiplier. -/
noncomputable section
open Complex Filter MeasureTheory Metric Set
open scoped Topology ComplexConjugate Real
namespace HilbertPolya.Weil

/-- Fourier evaluation at a complex ordinate. For a real frequency this
agrees with the Fourier convention in the prime form. -/
def fourierComplex (f : Signal) (w : ℂ) := laplace f (I * w)

/-- Before reality of the ordinates, the second factor in each product is
evaluated at the conjugate ordinate. The two signs come from evenization. -/
theorem multiplier_at_complex_ordinate (f : Signal) (w : ℂ) :
    multiplier f (I*w) =
      (fourierComplex f w * star (fourierComplex f (star w)) +
        fourierComplex f (-w) * star (fourierComplex f (-(star w)))) / 2 := by
  simp [multiplier, fourierComplex]

private theorem order_finite (w : ℂ) : analyticOrderAt centeredXi w ≠ ⊤ := by
  by_cases h : centeredXi w = 0
  · obtain ⟨m, hm⟩ := order_at_root h
    rw [hm]
    exact_mod_cast (ENat.natCast_ne_top (m + 1))
  · rw [(differentiable_centeredXi.analyticAt w).analyticOrderAt_eq_zero.mpr h]
    simp

/-- The logarithmic derivative has a simple polar part of residue the actual
complex analytic order of the centered xi function, including repeated zeros. -/
theorem centeredXi_logDeriv_germ (w : ℂ) : ∃ q : ℂ → ℂ, AnalyticAt ℂ q w ∧
    ∀ᶠ z in 𝓝[≠] w, logDeriv centeredXi z =
      (analyticOrderNatAt centeredXi w : ℂ) / (z-w) + q z := by
  let m := analyticOrderNatAt centeredXi w
  obtain ⟨g, hg, hgw, heq⟩ := ((differentiable_centeredXi.analyticAt w).analyticOrderNatAt_eq_iff
    (order_finite w) (n := m)).mp rfl
  let l : ℂ → ℂ := fun z => z-w
  have hfg : centeredXi =ᶠ[𝓝 w] (l ^ m) * g := by
    filter_upwards [heq] with z hz
    exact hz
  refine ⟨logDeriv g, hg.deriv.div hg hgw, ?_⟩
  have hnon := hg.continuousAt.eventually_ne hgw
  filter_upwards [nhdsWithin_le_nhds (logDeriv_congr_nhds hfg),
    nhdsWithin_le_nhds hg.eventually_analyticAt, nhdsWithin_le_nhds hnon,
    self_mem_nhdsWithin] with z h hz hgz hzw
  have hzw' : z - w ≠ 0 := sub_ne_zero.mpr hzw
  have hp : (l ^ m) z ≠ 0 := pow_ne_zero m hzw'
  have hd : DifferentiableAt ℂ (l ^ m) z :=
    ((differentiableAt_id.sub_const w).pow m)
  rw [h, logDeriv_mul z hp hgz hd hz.differentiableAt]
  change logDeriv (l · ^ m) z + _ = _
  rw [logDeriv_fun_pow (by dsimp [l]; fun_prop)]
  simp [l, logDeriv_apply, m, div_eq_mul_inv]

/-- The signed zeros in a compact set form a finite set before any
restriction on their real parts. -/
theorem finite_centeredXi_roots {K : Set ℂ} (hK : IsCompact K) :
    {z ∈ K | centeredXi z = 0}.Finite := by
  have hd := AnalyticOnNhd.codiscreteWithin_setOfPred_analyticOrderAt_eq_zero_or_top
    (f := centeredXi) (U := K) (fun z _ => differentiable_centeredXi.analyticAt z)
  apply (hK.finite_sdiff_of_mem_codiscreteWithin hd).subset
  rintro z ⟨hz, hzero⟩
  exact ⟨hz, fun h => h.elim
    ((differentiable_centeredXi.analyticAt z).analyticOrderAt_ne_zero.mpr hzero)
    (order_finite z)⟩

noncomputable def diskRoots (c : ℂ) (R : ℝ) : Finset ℂ :=
  (finite_centeredXi_roots (isCompact_closedBall c R)).toFinset

@[simp] theorem mem_diskRoots (c : ℂ) (R : ℝ) (w : ℂ) :
    w ∈ diskRoots c R ↔ w ∈ closedBall c R ∧ centeredXi w = 0 := by
  simp [diskRoots]

private def orderC (w : ℂ) : ℂ := analyticOrderNatAt centeredXi w

/-- Subtracting the true principal parts extends the logarithmic derivative
holomorphically on any set containing only the given finite list of zeros. -/
theorem centeredXi_regularPart (K : Set ℂ) (S : Finset ℂ)
    (hS : ∀ x ∈ K, centeredXi x = 0 → x ∈ S) :
    ∃ H : ℂ → ℂ, AnalyticOnNhd ℂ H K ∧
      ∀ z ∉ S, H z = logDeriv centeredXi z -
        ∑ w ∈ S, (analyticOrderNatAt centeredXi w : ℂ) / (z-w) := by
  classical
  choose q hq heq using centeredXi_logDeriv_germ
  let H (z : ℂ) := if z ∈ S then q z z - ∑ w ∈ S.erase z, orderC w / (z-w)
    else logDeriv centeredXi z - ∑ w ∈ S, orderC w / (z-w)
  refine ⟨H, ?_, fun z hz => if_neg hz⟩
  intro x hx
  by_cases hxS : x ∈ S
  · have hsmall : ∀ᶠ z in 𝓝 x, z ∉ S.erase x :=
      (S.erase x).finite_toSet.isClosed.isOpen_compl.mem_nhds (Finset.notMem_erase x S)
    have hl : AnalyticAt ℂ (fun z => q x z - ∑ w ∈ S.erase x, orderC w / (z-w)) x := by
      apply (hq x).sub
      apply Finset.analyticAt_fun_sum
      intro w hw
      exact analyticAt_const.div (analyticAt_id.sub analyticAt_const)
        (sub_ne_zero.mpr (Finset.mem_erase.mp hw).1.symm)
    apply hl.congr
    filter_upwards [hsmall, eventually_nhdsWithin_iff.mp (heq x)] with z hz h
    by_cases hzx : z = x
    · subst z
      simp [H, hxS]
    · have hzS : z ∉ S := fun hmem => hz (Finset.mem_erase.mpr ⟨hzx,hmem⟩)
      rw [show H z = _ from if_neg hzS, h hzx, ← Finset.sum_erase_add S _ hxS]
      dsimp [orderC]
      ring
  · have hsmall : ∀ᶠ z in 𝓝 x, z ∉ S :=
      S.finite_toSet.isClosed.isOpen_compl.mem_nhds hxS
    have hx0 : centeredXi x ≠ 0 := fun hz => hxS (hS x hx hz)
    have hl : AnalyticAt ℂ (fun z => logDeriv centeredXi z - ∑ w ∈ S, orderC w / (z-w)) x := by
      apply ((differentiable_centeredXi.analyticAt x).deriv.div
        (differentiable_centeredXi.analyticAt x) hx0).sub
      apply Finset.analyticAt_fun_sum
      intro w hw
      exact analyticAt_const.div (analyticAt_id.sub analyticAt_const)
        (sub_ne_zero.mpr (fun h => hxS (h ▸ hw)))
    exact hl.congr (hsmall.mono fun z hz => (if_neg hz).symm)

/-- Unconditional finite contour formula. Every weight is the true
complex analytic multiplicity and the integrand is the actual test multiplier. -/
theorem centeredXi_circle_residues (J : ℂ → ℂ) (hJ : Differentiable ℂ J) (c : ℂ) {R : ℝ} (hR : 0 < R)
    (hbd : ∀ z ∈ sphere c R, centeredXi z ≠ 0) :
    (∮ z in C(c,R), J z * logDeriv centeredXi z) =
      (2 * Real.pi * I) * ∑ w ∈ diskRoots c R,
        (analyticOrderNatAt centeredXi w : ℂ) * J w := by
  classical
  obtain ⟨H, hH, hHout⟩ := centeredXi_regularPart (closedBall c R) (diskRoots c R)
    (fun x hx hz => (mem_diskRoots c R x).mpr ⟨hx,hz⟩)
  let S := diskRoots c R
  have hzs {z : ℂ} (hz : z ∈ sphere c R) : z ∉ S :=
    fun h => hbd z hz ((mem_diskRoots c R z).mp h).2
  have hinside {w : ℂ} (hw : w ∈ S) : w ∈ ball c R := by
    have h := (mem_diskRoots c R w).mp hw
    exact lt_of_le_of_ne h.1 (fun he => hbd w he h.2)
  let term (w z : ℂ) := (z-w)⁻¹ • (orderC w * J z)
  have hct (w : ℂ) (hw : w ∈ S) : ContinuousOn (term w) (sphere c R) := by
    change ContinuousOn ((fun z : ℂ => (z-w)⁻¹) * (fun z : ℂ => orderC w * J z)) _
    apply ContinuousOn.mul
    · apply (continuous_id.sub continuous_const).continuousOn.inv₀
      intro z hz
      apply sub_ne_zero.mpr
      intro h
      change z = w at h
      exact hzs hz (h.symm ▸ hw)
    · exact (continuous_const.mul hJ.continuous).continuousOn
  have hreg : DifferentiableOn ℂ (fun z => J z * H z) (closedBall c R) :=
    hJ.differentiableOn.mul hH.differentiableOn
  have hzreg := (hreg.mono closure_ball_subset_closedBall).diffContOnCl.circleIntegral_eq_zero hR.le
  calc
    _ = ∮ z in C(c,R), (J z * H z) + ∑ w ∈ S, term w z := by
      apply circleIntegral.integral_congr hR.le
      intro z hz
      change J z * logDeriv centeredXi z = (J z * H z) + ∑ w ∈ S, term w z
      rw [hHout z (hzs hz)]
      change J z * _ = J z * (_ - ∑ w ∈ S, orderC w / (z-w)) + _
      rw [mul_sub, Finset.mul_sum]
      have hsum : (∑ w ∈ S, J z * (orderC w / (z-w))) = ∑ w ∈ S, term w z := by
        apply Finset.sum_congr rfl
        intro w _
        simp only [term, smul_eq_mul, div_eq_mul_inv]
        ring
      rw [hsum]
      ring
    _ = ∑ w ∈ S, ∮ z in C(c,R), term w z := by
      rw [circleIntegral.integral_add (hreg.continuousOn.mono sphere_subset_closedBall |>.circleIntegrable hR.le)
        ((continuousOn_finsetSum S hct).circleIntegrable hR.le),
        hzreg, zero_add, circleIntegral.integral_fun_sum (fun w hw => (hct w hw).circleIntegrable hR.le)]
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro w hw
      have hF : Differentiable ℂ (fun z => orderC w * J z) := (differentiable_const _).mul hJ
      exact hF.differentiableOn.circleIntegral_sub_inv_smul (hinside hw)

/-- The finite contour identity for the diagonal multiplier used by the
global formula. The input may be any finite complex linear combination. -/
theorem weil_circle_residues (f : tests) (c : ℂ) {R : ℝ} (hR : 0 < R)
    (hbd : ∀ z ∈ sphere c R, centeredXi z ≠ 0) :
    (∮ z in C(c,R), multiplier f.val z * logDeriv centeredXi z) =
      (2 * Real.pi * I) * ∑ w ∈ diskRoots c R,
        (analyticOrderNatAt centeredXi w : ℂ) * multiplier f.val w :=
  centeredXi_circle_residues _ (differentiable_test_multiplier f) c hR hbd

/-- The evenized cross-correlation multiplier with the first argument
conjugate-linear, as in the prime form. -/
def mixedMultiplier (f g : Signal) (z : ℂ) : ℂ :=
  (laplace g z * star (laplace f (-star z)) + laplace g (-z) * star (laplace f (star z))) / 2

@[simp] theorem mixedMultiplier_diagonal (f : Signal) : mixedMultiplier f f = multiplier f := rfl

theorem mixedMultiplier_at_complex_ordinate (f g : Signal) (w : ℂ) :
    mixedMultiplier f g (I*w) =
      (fourierComplex g w * star (fourierComplex f (star w)) +
       fourierComplex g (-w) * star (fourierComplex f (-(star w)))) / 2 := by
  simp [mixedMultiplier, fourierComplex]

/-- This is an integrated residue formula even when the two arguments
are independent complex tests. -/
theorem weil_mixed_circle_residues (f g : tests) (c : ℂ) {R : ℝ} (hR : 0 < R)
    (hbd : ∀ z ∈ sphere c R, centeredXi z ≠ 0) :
    (∮ z in C(c,R), mixedMultiplier f.val g.val z * logDeriv centeredXi z) =
      (2 * Real.pi * I) * ∑ w ∈ diskRoots c R,
        (analyticOrderNatAt centeredXi w : ℂ) * mixedMultiplier f.val g.val w := by
  apply centeredXi_circle_residues _ _ c hR hbd
  have hF := differentiable_laplace_compact (test_regular g).2
  have hbar := differentiable_laplace_compact
    ((test_regular f).2.comp_left (g := fun a : ℂ => star a) (star_zero ℂ))
  unfold mixedMultiplier
  simp only [← star_neg, conj_laplace]
  exact ((hF.mul (hbar.comp differentiable_neg)).add
    ((hF.comp differentiable_neg).mul hbar)).div_const _

end HilbertPolya.Weil
