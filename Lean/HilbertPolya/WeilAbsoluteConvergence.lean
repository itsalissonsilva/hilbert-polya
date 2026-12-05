import HilbertPolya.WeilCountGrowth
import HilbertPolya.WeilStripDecay

noncomputable section
open Complex Metric
namespace HilbertPolya.Weil

private abbrev Root := {z : ℂ // centeredXi z = 0}

/-- The ordinary Euler-product zero-free half-plane and the functional
equation place the centered roots in the closed strip. -/
theorem centeredXi_root_in_strip {w : ℂ} (hw : centeredXi w = 0) : |w.re| ≤ 1/2 := by
  have right (v : ℂ) (hv : centeredXi v = 0) : v.re ≤ 1/2 := by
    by_contra! h
    let s : ℂ := 1/2 + v
    have hs : 1 < s.re := by dsimp [s]; norm_num; linarith
    have h₀ : s ≠ 0 := by intro he; norm_num [he] at hs
    have h₁ : s ≠ 1 := by intro he; simp [he] at hs
    have he : 2*centeredXi v = s*(s-1)*completedRiemannZeta s := by
      rw [completedRiemannZeta_eq]
      change 2*((1+s*(s-1)*completedRiemannZeta₀ s)/2) = _
      field_simp [h₀, sub_ne_zero.mpr h₁.symm]; ring
    have hΛ : completedRiemannZeta s = 0 := by
      rw [hv, mul_zero] at he
      exact (mul_eq_zero.mp he.symm).resolve_left (mul_ne_zero h₀ (sub_ne_zero.mpr h₁))
    apply riemannZeta_ne_zero_of_one_le_re hs.le
    rw [riemannZeta_def_of_ne_zero h₀, hΛ, zero_div]
  apply abs_le.mpr
  have hneg := right (-w) (by rwa [centeredXi_neg])
  simp only [Complex.neg_re] at hneg
  exact ⟨by linarith, right w hw⟩

private def bin (w : Root) := ⌊‖w.val‖⌋₊ + 1
private def mass (w : Root) : ℝ := analyticOrderNatAt centeredXi w

private theorem bin_mass (s : Finset Root) (n : ℕ) :
    ∑ w ∈ s.filter (fun w => bin w = n), mass w ≤ (xiDiskCount (n+2) : ℝ) := by
  classical
  let t := s.filter (fun w => bin w = n)
  have hmap : t.image Subtype.val ⊆ diskRoots (1/2) (n+2) := by
    intro z hz
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hz
    have hb := (Finset.mem_filter.mp hw).2
    have hnorm : ‖w.val‖ < (n:ℝ) := by
      rw [← hb]; simpa [bin] using (Nat.lt_floor_add_one ‖w.val‖)
    apply (mem_diskRoots _ _ _).mpr
    refine ⟨?_,w.property⟩
    rw [Metric.mem_closedBall, dist_eq_norm]
    have h := norm_sub_le w.val (1/2:ℂ)
    norm_num at h
    linarith
  change ∑ w ∈ t, ((analyticOrderNatAt centeredXi w : ℕ):ℝ) ≤ _
  rw [← Finset.sum_image (f := fun z : ℂ => (analyticOrderNatAt centeredXi z : ℝ))
    (fun x _ y _ he => Subtype.ext he), xiDiskCount, Nat.cast_sum]
  exact Finset.sum_le_sum_of_subset_of_nonneg hmap (fun _ _ _ => Nat.cast_nonneg _)

private theorem bin_test (f : tests) : ∃ D : ℝ, 0 ≤ D ∧ ∀ w : Root,
    (bin w : ℝ)^4 * ‖multiplier f.val w‖ ≤ D := by
  obtain ⟨A,hA,h⟩ := multiplier_strip_rapid (1/2) 4 f
  obtain ⟨B,hB,h₀⟩ := multiplier_strip_rapid (1/2) 0 f
  simp only [pow_zero,one_mul] at h₀
  refine ⟨16*(A+B), by positivity, fun w => ?_⟩
  have hw : (bin w:ℝ) ≤ ‖w.val‖ + 1 := by
    dsimp [bin]; push_cast; linarith [Nat.floor_le (norm_nonneg w.val)]
  have hr := centeredXi_root_in_strip w.property
  by_cases hlarge : 1 ≤ ‖w.val‖
  · have hpow := pow_le_pow_left₀ (by positivity : 0 ≤ (bin w : ℝ))
      (by linarith : (bin w : ℝ) ≤ 2*‖w.val‖) 4
    rw [mul_pow] at hpow
    nlinarith only [mul_le_mul_of_nonneg_right hpow (norm_nonneg (multiplier f.val w)), h w hr, hB]
  · have hpow := pow_le_pow_left₀ (by positivity : 0 ≤ (bin w : ℝ))
      (by linarith : (bin w : ℝ) ≤ 2) 4
    nlinarith only [mul_le_mul_of_nonneg_right hpow (norm_nonneg (multiplier f.val w)), h₀ w hr, hA]

/-- Absolute convergence of the centered xi residue sum in the mixed Weil
formula, including every root with its analytic multiplicity. -/
theorem summable_weil_residue_norm (f : tests) :
    Summable (fun w : {z : ℂ // centeredXi z = 0} =>
      (analyticOrderNatAt centeredXi w : ℝ) * ‖multiplier f.val w‖) := by
  classical
  obtain ⟨D,hD,ht⟩ := bin_test f
  obtain ⟨A,hA,hcount⟩ := xi_disk_count_quadratic
  let g (n : ℕ) : ℝ := (16*A*D)*(1/(n:ℝ)^2)
  have hg : Summable g := (Real.summable_one_div_nat_pow.mpr (by norm_num : 1<2)).mul_left _
  let j (w : Root) : ℝ := mass w * ‖multiplier f.val w‖
  change Summable j
  apply summable_of_sum_le (c := ∑' n, g n) (fun w => mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _))
  intro s
  change ∑ w ∈ s, j w ≤ _
  rw [← Finset.sum_fiberwise_of_maps_to (s := s) (t := s.image bin) (g := bin)
    (fun w => Finset.mem_image_of_mem bin) j]
  apply (Finset.sum_le_sum ?_).trans (hg.sum_le_tsum (s.image bin) (fun n _ => by dsimp [g]; positivity))
  intro n hn
  obtain ⟨w,_,rfl⟩ := Finset.mem_image.mp hn
  set n := bin w
  have hnp : (0:ℝ)<n := by dsimp [n,bin]; positivity
  have hn₁ : (1:ℝ)≤n := by
    dsimp [n,bin]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) ⌊‖w.val‖⌋₊]
  let t := s.filter (fun v => bin v = n)
  have H : ∑ v ∈ t, j v ≤ (∑ v ∈ t, mass v) * (D/(n:ℝ)^4) := by
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro v hv
    have hh := ht v
    rw [(Finset.mem_filter.mp hv).2] at hh
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    apply (le_div_iff₀ (by positivity)).mpr
    linarith
  have hN := hcount (n+2) (by omega)
  push_cast at hN
  have hmass := (bin_mass s n).trans hN
  apply H.trans
  apply (mul_le_mul_of_nonneg_right hmass (by positivity : 0 ≤ D/(n:ℝ)^4)).trans
  change A*((n:ℝ)+2+1)^2 * (D/(n:ℝ)^4) ≤ 16*A*D*(1/(n:ℝ)^2)
  have hpow := pow_le_pow_left₀ (by positivity : 0 ≤ (n:ℝ)+2+1)
    (by linarith : (n:ℝ)+2+1 ≤ 4*(n:ℝ)) 2
  have hnum : A*((n:ℝ)+2+1)^2*D ≤ 16*A*D*(n:ℝ)^2 := by
    nlinarith only [mul_le_mul_of_nonneg_left hpow (mul_nonneg hA hD)]
  calc
    _ = A*((n:ℝ)+2+1)^2*D/(n:ℝ)^4 := by ring
    _ ≤ (16*A*D*(n:ℝ)^2)/(n:ℝ)^4 := div_le_div_of_nonneg_right hnum (by positivity)
    _ = _ := by field_simp <;> ring

/-- The summand in the project's exact mixed formula is unconditionally
summable over all centered zeros, before any proof of positivity. -/
theorem summable_weil_residue_re (f : tests) :
    Summable (fun w : {z : ℂ // centeredXi z = 0} =>
      (analyticOrderNatAt centeredXi w : ℝ) * (multiplier f.val w).re) := by
  apply (summable_weil_residue_norm f).of_norm_bounded
  intro w
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
  exact mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (Nat.cast_nonneg _)

end HilbertPolya.Weil
