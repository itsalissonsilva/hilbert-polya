import HilbertPolya.WeilRectangle
import HilbertPolya.WeilFullVertical
import HilbertPolya.WeilHorizontal
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

noncomputable section
open Complex Filter MeasureTheory Set
open scoped Topology
namespace HilbertPolya.Weil

private abbrev XiRoot := {z : ℂ // centeredXi z = 0}

private def rootEmbedding (t : ℝ) : {z // z ∈ rectRoots (-1) 1 (-t) t} ↪ XiRoot where
  toFun z := ⟨z, ((mem_rectRoots _ _ _ _ _).mp z.property).2⟩
  inj' _ _ h := Subtype.ext (congrArg (fun z : XiRoot => z.val) h)

private def typedRectRoots (t : ℝ) : Finset XiRoot :=
  (rectRoots (-1) 1 (-t) t).attach.map (rootEmbedding t)

private theorem rectRootSum_tendsto (f : tests) (T : ℕ → ℝ) (ht : Tendsto T atTop atTop) :
    Tendsto (fun n => ∑ w ∈ rectRoots (-1) 1 (-T n) (T n),
      (analyticOrderNatAt centeredXi w : ℂ)*multiplier f.val w) atTop
      (𝓝 (∑' w : XiRoot, (analyticOrderNatAt centeredXi w : ℂ)*multiplier f.val w)) := by
  classical
  let q (w : XiRoot) := (analyticOrderNatAt centeredXi w : ℂ)*multiplier f.val w
  have hs : Summable q := by
    apply Summable.of_norm
    simpa [q,norm_mul] using summable_weil_residue_norm f
  have hsets : Tendsto (fun n => typedRectRoots (T n)) atTop atTop := by
    apply tendsto_atTop.2
    intro s
    apply (eventually_all_finset s).mpr
    intro w _
    filter_upwards [ht.eventually_ge_atTop |w.val.im|] with n hn
    have hw := abs_le.mp (centeredXi_root_in_strip w.property)
    have hi := abs_le.mp hn
    have mem : w.val ∈ rectRoots (-1) 1 (-T n) (T n) :=
      (mem_rectRoots _ _ _ _ _).mpr ⟨⟨⟨by linarith [hw.1],by linarith [hw.2]⟩,hi⟩,w.property⟩
    exact Finset.mem_map.mpr ⟨⟨w.val,mem⟩,Finset.mem_attach _ _,Subtype.ext rfl⟩
  have H := hs.hasSum.comp hsets
  apply H.congr'
  filter_upwards with n
  simp only [Function.comp_apply,typedRectRoots,Finset.sum_map]
  exact Finset.sum_attach _ (fun z => (analyticOrderNatAt centeredXi z : ℂ)*multiplier f.val z)

private def integrand (f : tests) (z : ℂ) := multiplier f.val z * logDeriv centeredXi z

private theorem integrand_odd (f : tests) (z : ℂ) : integrand f (-z) = -integrand f z := by
  have hev : (centeredXi ∘ (fun z : ℂ => -z)) = centeredXi := funext centeredXi_neg
  have h := ((differentiable_centeredXi (-z)).hasDerivAt.comp z (hasDerivAt_id z).neg).deriv
  change deriv (centeredXi ∘ (fun z : ℂ => -z)) z = _ at h
  rw [hev] at h
  simp only [mul_neg, mul_one] at h
  have hd : deriv centeredXi (-z) = -deriv centeredXi z := by rw [h,neg_neg]
  simp [integrand,multiplier_neg,logDeriv_apply,centeredXi_neg,hd] <;> ring

private def horizontal (f : tests) (T : ℝ) := ∫ x : ℝ in (-1:ℝ)..1, integrand f ((x:ℂ)+T*I)
private def vertical (f : tests) (T : ℝ) := ∫ t : ℝ in -T..T, integrand f (1+(t:ℂ)*I)

private theorem mirror {g h : ℝ → ℂ} (B : ℝ) (hh : ∀ x : ℝ, g x = -h (-x)) :
    (∫ x in -B..B, g x) = -(∫ x in -B..B, h x) := by
  simp_rw [hh]
  rw [intervalIntegral.integral_neg,intervalIntegral.integral_comp_neg,neg_neg]

private theorem contour_symmetry (f : tests) (T : ℝ) :
    rectBoundary (integrand f) (-1) 1 (-T) T =
      -2*horizontal f T + 2*I*vertical f T := by
  let F := integrand f
  have hH : horizontal f (-T) = -horizontal f T := by
    apply mirror (1:ℝ)
    intro x
    change integrand f _ = -integrand f _
    rw [← integrand_odd f]
    congr 1
    push_cast
    ring
  have hV : (∫ t : ℝ in -T..T, F ((-1:ℂ)+(t:ℂ)*I)) = -vertical f T := by
    apply mirror T
    intro x
    change integrand f _ = -integrand f _
    rw [← integrand_odd f]
    congr 1
    push_cast
    ring
  change (∫ x : ℝ in (-1:ℝ)..1, 1*F (((-T : ℝ):ℂ)*I+(x:ℂ)*1)) -
    (∫ x : ℝ in (-1:ℝ)..1, 1*F ((T:ℂ)*I+(x:ℂ)*1)) +
    (∫ t : ℝ in -T..T, I*F (1+(t:ℂ)*I)) -
    (∫ t : ℝ in -T..T, I*F (((-1:ℝ):ℂ)+(t:ℂ)*I)) = _
  simp only [one_mul,mul_one,Complex.ofReal_neg,Complex.ofReal_one,
    intervalIntegral.integral_const_mul,add_comm (-((T:ℂ))*I),add_comm ((T:ℂ)*I)]
  rw [← Complex.ofReal_neg T]
  change horizontal f (-T) - horizontal f T + I*vertical f T - I*(∫ t : ℝ in -T..T, F ((-1:ℂ)+(t:ℂ)*I)) = _
  rw [hH,hV]
  ring

open CutoffEstimate

/-- The full finite rectangle totals recover the prime form along good heights.
This limit is independent of the arithmetic argument giving the totals a sign. -/
theorem rectTotal_tendsto_form_of_heights (T : ℕ → ℝ)
    (ht : Tendsto T atTop atTop) (hp : ∀ n, 0 < T n)
    (hb : ∀ n z, z ∈ rectFrame (-1) 1 (-T n) (T n) → centeredXi z ≠ 0)
    (k : ℕ) (M : ℝ) (hM : 0 ≤ M)
    (hL : ∀ n x, x ∈ Icc (-1:ℝ) 1 → ‖logDeriv centeredXi ((x:ℂ)+(T n)*I)‖ ≤ M*(T n)^k)
    (f : tests) :
    Tendsto (fun n => ∑ w ∈ rectRoots (-1) 1 (-T n) (T n),
      (analyticOrderNatAt centeredXi w : ℂ) * multiplier f.val w) atTop
      (𝓝 ((form f.val f.val).re : ℂ)) := by
  have hψ : GammaHarmonicLimit := GammaEuler.harmonic_limit
  let V := ∫ t : ℝ, integrand f (1+(t:ℂ)*I)
  have hV : Tendsto (fun n => vertical f (T n)) atTop (𝓝 V) := by
    have hi := integrable_full_vertical_angular hψ f
    apply intervalIntegral_tendsto_integral _ (tendsto_neg_atTop_atBot.comp ht) ht
    simpa only [integrand,logDeriv_apply,mul_comm] using hi
  obtain ⟨C,hC,herr⟩ := weil_horizontal_error f k
  have hH : Tendsto (fun n => horizontal f (T n)) atTop (𝓝 0) := by
    have e (n : ℕ) : ‖horizontal f (T n)‖ ≤ 2*C*M/T n := by
      simpa [horizontal,integrand,abs_of_pos (hp n)] using herr (logDeriv centeredXi) (T n) M
        (abs_pos.mpr (hp n).ne') hM (by simpa [abs_of_pos (hp n)] using hL n)
    exact squeeze_zero_norm e (tendsto_const_nhds.div_atTop ht)
  have hc : Tendsto (fun n => rectBoundary (integrand f) (-1) 1 (-T n) (T n))
      atTop (𝓝 (2*I*V)) := by
    simp_rw [contour_symmetry]
    simpa using (hH.const_mul (-2)).add (hV.const_mul (2*I))
  have hver : (Real.pi:ℂ)⁻¹ * V = ((form f.val f.val).re : ℂ) := by
    simpa only [V,integrand,logDeriv_apply,mul_comm] using weil_full_vertical_angular hψ f
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hc' := hc.div_const (2*(Real.pi:ℂ)*I)
  have hscale : 2*I*V/(2*(Real.pi:ℂ)*I) = ((form f.val f.val).re : ℂ) := by
    rw [← hver]
    field_simp [hπ, I_ne_zero]
    <;> ring
  rw [hscale] at hc'
  apply hc'.congr'
  filter_upwards with n
  unfold integrand
  rw [centeredXi_rect_residues _ (differentiable_test_multiplier f)
    (by norm_num : (-1:ℝ)≤1) (by linarith [hp n] : -T n ≤ T n) (hb n)]
  exact mul_div_cancel_left₀ _ (mul_ne_zero (mul_ne_zero (by norm_num) hπ) I_ne_zero)

/-- Exhausting the same rectangles gives the unconditional mixed explicit formula. -/
theorem mixedExplicitFormula_of_heights (T : ℕ → ℝ)
    (ht : Tendsto T atTop atTop) (hp : ∀ n, 0 < T n)
    (hb : ∀ n z, z ∈ rectFrame (-1) 1 (-T n) (T n) → centeredXi z ≠ 0)
    (k : ℕ) (M : ℝ) (hM : 0 ≤ M)
    (hL : ∀ n x, x ∈ Icc (-1:ℝ) 1 → ‖logDeriv centeredXi ((x:ℂ)+(T n)*I)‖ ≤ M*(T n)^k) :
    MixedExplicitFormula := by
  intro f
  let Q (w : XiRoot) := (analyticOrderNatAt centeredXi w : ℂ)*multiplier f.val w
  have heq : (∑' w, Q w) = ((form f.val f.val).re : ℂ) :=
    tendsto_nhds_unique (rectRootSum_tendsto f T ht)
      (rectTotal_tendsto_form_of_heights T ht hp hb k M hM hL f)
  have hs : Summable Q := by
    apply Summable.of_norm
    simpa [Q,norm_mul] using summable_weil_residue_norm f
  have hs' := hs.hasSum
  rw [heq] at hs'
  simpa [Q,Complex.mul_re] using Complex.reCLM.hasSum hs'

end HilbertPolya.Weil

