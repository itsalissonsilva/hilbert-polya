import HilbertPolya.WindowCutoff
import HilbertPolya.WeilRectangle

noncomputable section
open Complex Filter MeasureTheory Set
open scoped Topology
namespace HilbertPolya.Weil
open CutoffEstimate

private abbrev integrand (f : tests) (z : ℂ) := multiplier f.val z * logDeriv centeredXi z

private theorem integrand_odd (f : tests) (z : ℂ) : integrand f (-z) = -integrand f z := by
  have hev : (centeredXi ∘ (fun z : ℂ => -z)) = centeredXi := funext centeredXi_neg
  have h := ((differentiable_centeredXi (-z)).hasDerivAt.comp z (hasDerivAt_id z).neg).deriv
  change deriv (centeredXi ∘ (fun z : ℂ => -z)) z = _ at h
  rw [hev] at h
  simp only [mul_neg, mul_one] at h
  have hd : deriv centeredXi (-z) = -deriv centeredXi z := by rw [h,neg_neg]
  simp [integrand,multiplier_neg,logDeriv_apply,centeredXi_neg,hd] <;> ring

private def EntireApproximation (F : ℂ → ℂ) (K : Set ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ P : ℂ → ℂ, Differentiable ℂ P ∧ ∀ z ∈ K, ‖F z-P z‖ ≤ ε

/- One cutoff sequence approximates the entire frame. Division by xi here is only
on the compact frame itself, with no restriction on its zeros in the interior. -/
private theorem approximate_right (hw : SparsePrimeWindows) (f : tests)
    {K : Set ℂ} (hK : IsCompact K) {a b : ℝ} (ha : 0 < a)
    (hstrip : ∀ z ∈ K, a ≤ z.re ∧ z.re ≤ b)
    (hbd : ∀ z ∈ K, centeredXi z ≠ 0) : EntireApproximation (integrand f) K := by
  obtain ⟨d⟩ := signedWindowData_of_correlationWindows GammaEuler.harmonic_limit f
    (actual_primeCorrelation_windows hw f)
  obtain ⟨C₀,hC₀,coarse⟩ := exists_primeCorrelation_global f
  obtain ⟨M,U,hU,htop,hwin⟩ := d.windows (a/4) (by positivity)
  let C := max C₀ M
  have hglob (u : ℝ) (hu : 0 ≤ u) : |primeCorrelation f u| ≤ C * Real.exp (2*u) := by
    simpa [abs_of_nonneg hu] using (coarse u).trans
      (mul_le_mul_of_nonneg_right (le_max_left C₀ M) (Real.exp_pos _).le)
  have hlocal (n : ℕ) (u : ℝ) (hu : u ∈ Icc (120/121*U n) (122/121*U n)) :
      |primeCorrelation f u| ≤ C * Real.exp (a/4*u) := (hwin n u hu).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)
  obtain ⟨⟨A,hA⟩,_⟩ := converges f d.correction K U ha hstrip (hC₀.trans (le_max_left _ _))
    hU htop hglob hlocal (integrableOn_momentDensity b)
    (causal_integrable_of_reflection f d.reflected hC₀ coarse)
    (fun n z _ => d.crossing (U n) (hU n) z)
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn
    (differentiable_centeredXi.continuous.continuousOn.inv₀ hbd)
  have ht := Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (htop.const_mul_atTop (by linarith : 0 < a/2))
  have he : Tendsto (fun n => A * Real.exp (-(a/2 * U n)) * max B 0) atTop (𝓝 0) := by
    simpa using (ht.const_mul A).mul_const (max B 0)
  intro ε hε
  obtain ⟨n,hn⟩ := (he.eventually_lt_const hε).exists
  refine ⟨primeCutoff f (U n) - d.correction,
    (differentiable_primeCutoff f _).sub d.entire, fun z hz => ?_⟩
  have hxi := hbd z hz
  have eqn : integrand f z - (primeCutoff f (U n) - d.correction) z =
      -((centeredXi * primeCutoff f (U n)) z -
      (multiplier f.val * deriv centeredXi + centeredXi * d.correction) z) *
        (centeredXi z)⁻¹ := by
    simp only [integrand, logDeriv_apply, Pi.sub_apply, Pi.mul_apply, Pi.add_apply]
    field_simp [hxi]
    <;> ring
  rw [eqn, norm_mul, norm_neg]
  exact (mul_le_mul (hA n z hz) ((hB z hz).trans (le_max_left _ _))
    (norm_nonneg _) ((norm_nonneg _).trans (hA n z hz))).trans hn.le

private theorem compact_frame (a b c d : ℝ) : IsCompact (rectFrame a b c d) := by
  have hB : IsClosed {z : ℂ | z.re = a ∨ z.re = b ∨ z.im = c ∨ z.im = d} :=
    (isClosed_eq continuous_re continuous_const).union
      ((isClosed_eq continuous_re continuous_const).union
        ((isClosed_eq continuous_im continuous_const).union (isClosed_eq continuous_im continuous_const)))
  exact (isCompact_Icc.reProdIm isCompact_Icc).inter_right hB

private theorem approximate_frame (hw : SparsePrimeWindows) (f : tests)
    {a b c d : ℝ} (hside : 0 < a ∨ b < 0)
    (hbd : ∀ z ∈ rectFrame a b c d, centeredXi z ≠ 0) :
    EntireApproximation (integrand f) (rectFrame a b c d) := by
  let K := rectFrame a b c d
  have hstrip (z : ℂ) (hz : z ∈ K) : a ≤ z.re ∧ z.re ≤ b :=
    (Complex.mem_reProdIm.mp hz.1).1
  rcases hside with hr | hl
  · exact approximate_right hw f (compact_frame a b c d) hr hstrip hbd
  · let K' := (fun z : ℂ => -z) '' K
    have hk' : IsCompact K' := (compact_frame a b c d).image continuous_neg
    have hs' : ∀ z ∈ K', -b ≤ z.re ∧ z.re ≤ -a := by
      rintro _ ⟨z,hz,rfl⟩
      exact ⟨by simpa using neg_le_neg (hstrip z hz).2, by simpa using neg_le_neg (hstrip z hz).1⟩
    have hb' : ∀ z ∈ K', centeredXi z ≠ 0 := by
      rintro _ ⟨z,hz,rfl⟩
      simpa [centeredXi_neg] using hbd z hz
    intro ε hε
    obtain ⟨P,hP,he⟩ := approximate_right hw f hk' (neg_pos.mpr hl) hs' hb' ε hε
    refine ⟨fun z => -P (-z), (hP.comp differentiable_neg).neg, fun z hz => ?_⟩
    have H := he (-z) ⟨z,hz,rfl⟩
    rw [integrand_odd] at H
    calc
      ‖integrand f z - -P (-z)‖ = ‖-(-integrand f z - P (-z))‖ := by
        congr 1
        ring
      _ ≤ ε := by simpa only [norm_neg] using H

private theorem integral_zero_of_approximation {F : ℂ → ℂ} {a b c d : ℝ}
    (hab : a ≤ b) (hcd : c ≤ d) (hF : ContinuousOn F (rectFrame a b c d))
    (happrox : EntireApproximation F (rectFrame a b c d)) : rectBoundary F a b c d = 0 := by
  classical
  let K := rectFrame a b c d
  have hor (y : ℝ) (hy : y = c ∨ y = d) :
      MapsTo (fun t : ℝ => (y:ℂ)*I+(t:ℂ)*1) (uIcc a b) K := by
    intro t ht
    rw [uIcc_of_le hab] at ht
    rcases hy with rfl | rfl <;>
      simpa [K,rectFrame,Complex.mem_reProdIm,Complex.add_re,Complex.add_im,hcd] using ht
  have ver (x : ℝ) (hx : x = a ∨ x = b) :
      MapsTo (fun t : ℝ => (x:ℂ)+(t:ℂ)*I) (uIcc c d) K := by
    intro t ht
    rw [uIcc_of_le hcd] at ht
    rcases hx with rfl | rfl <;>
      simpa [K,rectFrame,Complex.mem_reProdIm,Complex.add_re,Complex.add_im,hab] using ht
  by_contra hne
  let N := ‖rectBoundary F a b c d‖
  have hN : 0 < N := norm_pos_iff.mpr hne
  let L := 2*|b-a|+2*|d-c|
  have hL : 0 ≤ L := by dsimp [L]; positivity
  let ε := N/(L+1)
  have hε : 0 < ε := div_pos hN (by linarith)
  obtain ⟨P,hP,he⟩ := happrox ε hε
  let G := fun z => F z - P z
  have hsplit : rectBoundary F a b c d = rectBoundary G a b c d := by
    have hs := rectBoundary_split (Finset.univ : Finset Unit) F P (fun _ => G) hab hcd
      hP.continuous.continuousOn (fun _ _ => hF.sub hP.continuous.continuousOn)
      (fun z _ => by simp [G])
    simpa [rectBoundary_zero hP.differentiableOn] using hs
  have edge_bound (x v : ℂ) (l r : ℝ) (hv : ‖v‖ = 1)
      (hm : MapsTo (fun t : ℝ => x+(t:ℂ)*v) (uIcc l r) K) :
      ‖∫ t : ℝ in l..r, v * G (x+(t:ℂ)*v)‖ ≤ ε * |r-l| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro t ht
    rw [norm_mul,hv,one_mul]
    exact he _ (hm (uIoc_subset_uIcc ht))
  let B (x v : ℂ) (l r : ℝ) := ∫ t : ℝ in l..r, v * G (x+(t:ℂ)*v)
  have hN' : N ≤ ε*L := by
    change ‖rectBoundary F a b c d‖ ≤ _
    rw [hsplit]
    change ‖B (c*I) 1 a b - B (d*I) 1 a b + B b I c d - B a I c d‖ ≤ _
    have h₁ := edge_bound (c*I) 1 a b norm_one (hor c (Or.inl rfl))
    have h₂ := edge_bound (d*I) 1 a b norm_one (hor d (Or.inr rfl))
    have h₃ := edge_bound b I c d norm_I (ver b (Or.inr rfl))
    have h₄ := edge_bound a I c d norm_I (ver a (Or.inl rfl))
    change ‖B _ _ _ _‖ ≤ _ at h₁ h₂ h₃ h₄
    calc
      _ ≤ ‖B (c*I) 1 a b - B (d*I) 1 a b + B b I c d‖ + ‖B a I c d‖ := norm_sub_le _ _
      _ ≤ (‖B (c*I) 1 a b - B (d*I) 1 a b‖ + ‖B b I c d‖) + ‖B a I c d‖ := by gcongr; apply norm_add_le
      _ ≤ ((‖B (c*I) 1 a b‖ + ‖B (d*I) 1 a b‖) + ‖B b I c d‖) + ‖B a I c d‖ := by gcongr; apply norm_sub_le
      _ ≤ ε*L := by dsimp [L]; linarith
  have hprod : ε*(L+1)=N := div_mul_cancel₀ _ (by linarith)
  linarith

/-- The signed theta cutoffs cancel the sum of the residues in an outer
rectangle. The hypothesis on zeros is confined to its four edges. -/
theorem outer_rect_residueTotal_zero (hw : SparsePrimeWindows) (f : tests)
    {a b R : ℝ} (hab : a ≤ b) (hR : 0 ≤ R) (hside : 0 < a ∨ b < 0)
    (hbd : ∀ z ∈ rectFrame a b (-R) R, centeredXi z ≠ 0) :
    (∑ w ∈ rectRoots a b (-R) R,
      (analyticOrderNatAt centeredXi w : ℂ)*multiplier f.val w) = 0 := by
  have hcd : -R ≤ R := by linarith
  have hc : ContinuousOn (integrand f) (rectFrame a b (-R) R) :=
    (differentiable_test_multiplier f).continuous.continuousOn.mul
      (differentiable_centeredXi.deriv.continuous.continuousOn.div
        differentiable_centeredXi.continuous.continuousOn hbd)
  have hzero := integral_zero_of_approximation hab hcd hc (approximate_frame hw f hside hbd)
  rw [show rectBoundary (integrand f) a b (-R) R = _ from
    centeredXi_rect_residues _ (differentiable_test_multiplier f) hab hcd hbd] at hzero
  exact (mul_eq_zero.mp hzero).resolve_left (by norm_num)

end HilbertPolya.Weil
