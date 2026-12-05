import HilbertPolya.XiRegularLog

noncomputable section
open Complex Metric Set Filter MeromorphicOn
open scoped Topology
namespace HilbertPolya.Weil

private lemma fixed_order_translate (u : ℂ) :
    analyticOrderAt fixedCenterXi u = analyticOrderAt centeredXi (1/2+u) := by
  let t := fun v : ℂ => 1/2+v
  have hd : HasDerivAt t 1 u := (hasDerivAt_id' u).const_add _
  exact analyticOrderAt_comp_of_deriv_ne_zero
    (show AnalyticAt ℂ t u from analyticAt_const.add analyticAt_id) (by rw [hd.deriv]; exact one_ne_zero)

private lemma xi_ball_divisor {R : ℝ} {u : ℂ} (hu : u ∈ ball 0 R) :
    divisor fixedCenterXi (ball 0 R) u = (analyticOrderNatAt centeredXi (1/2+u) : ℤ) := by
  have hf : AnalyticOnNhd ℂ fixedCenterXi (ball 0 R) := fun z _ => differentiable_fixedCenterXi.analyticAt z
  rw [MeromorphicOn.AnalyticOnNhd.divisor_apply hf hu, fixed_order_translate]
  by_cases h : centeredXi (1/2+u) = 0
  · obtain ⟨n,hn⟩ := order_at_root h
    have he : analyticOrderAt centeredXi (1/2+u) = ((n+1 : ℕ) : ℕ∞) := by
      simpa only [Nat.cast_add,Nat.cast_one] using hn
    rw [analyticOrderNatAt,he] <;> rfl
  · rw [analyticOrderNatAt,(differentiable_centeredXi.analyticAt _).analyticOrderAt_eq_zero.mpr h] <;> rfl

theorem shifted_disk_root_inside {R : ℝ} (hbd : ∀ v ∈ sphere (0:ℂ) R, fixedCenterXi v ≠ 0)
    {w : ℂ} (hw : w ∈ diskRoots (1/2) R) : w-1/2 ∈ ball 0 R := by
  obtain ⟨hR,hz⟩ := (mem_diskRoots _ _ _).mp hw
  have he : fixedCenterXi (w-1/2) = 0 := by
    rwa [fixedCenterXi,show 1/2+(w-1/2)=w by ring]
  have hnorm : ‖w-1/2‖ ≤ R := by simpa only [mem_closedBall,dist_eq_norm] using hR
  rw [mem_ball_zero_iff]
  exact hnorm.lt_of_ne (fun hh => hbd _ (by simpa only [mem_sphere,dist_zero_right] using hh) he)

private theorem disk_factor_reindex {R : ℝ} (hbd : ∀ v ∈ sphere (0:ℂ) R, fixedCenterXi v ≠ 0)
    (v : ℂ) :
    (∏ᶠ u : ℂ, (canonicalFactor R u v)^(divisor fixedCenterXi (ball 0 R) u)) =
     ∏ w ∈ diskRoots (1/2) R, (canonicalFactor R (w-1/2) v)^(analyticOrderNatAt centeredXi w) := by
  classical
  let S := diskRoots (1/2) R
  let t := fun w : ℂ => w-1/2
  let d := divisor fixedCenterXi (ball 0 R)
  have hs : Function.mulSupport (fun u : ℂ => (canonicalFactor R u v)^(d u)) ⊆
      (S.image t : Set ℂ) := by
    intro u hu
    have hd : d u ≠ 0 := by intro hz; exact hu (by simp [hz])
    have hb := d.supportWithinDomain hd
    have hn : fixedCenterXi u = 0 := by
      by_contra h
      apply hd
      rw [show d u = _ from xi_ball_divisor hb]
      have h' : centeredXi (1/2+u) ≠ 0 := h
      rw [analyticOrderNatAt,(differentiable_centeredXi.analyticAt _).analyticOrderAt_eq_zero.mpr h'] <;> rfl
    refine Finset.mem_image.mpr ⟨1/2+u,(mem_diskRoots _ _ _).mpr ⟨?_,hn⟩,?_⟩
    · rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left]
      exact (mem_ball_zero_iff.mp hb).le
    · dsimp [t]; ring
  rw [finprod_eq_prod_of_mulSupport_subset _ hs, Finset.prod_image (by
    intro a _ b _ h
    calc
      a = (a-1/2)+1/2 := (sub_add_cancel _ _).symm
      _ = (b-1/2)+1/2 := congrArg (fun w : ℂ => w+1/2) h
      _ = b := sub_add_cancel _ _ : Set.InjOn t (S : Set ℂ))]
  apply Finset.prod_congr rfl
  intro w hw
  have h := xi_ball_divisor (shifted_disk_root_inside hbd hw)
  rw [show 1/2+(w-1/2)=w by ring] at h
  change (canonicalFactor R (w-1/2) v)^(divisor fixedCenterXi (ball 0 R) (w-1/2)) = _
  rw [h,zpow_natCast]

/-- At a regular point of the disk, the zero-free analytic factor equals
the actual function multiplied by the finite reciprocal Blaschke product.
Each exponent is the analytic multiplicity of the original centered zero. -/
theorem fixedCenterXi_disk_product_at {R : ℝ} (hR : 0 < R) {g : ℂ → ℂ}
    (D : ECanonicalDecomp fixedCenterXi g R) (hbd : ∀ v ∈ sphere (0:ℂ) R, fixedCenterXi v ≠ 0)
    {v : ℂ} (hv : v ∈ closedBall 0 R) (hfv : fixedCenterXi v ≠ 0) :
    g v = (∏ w ∈ diskRoots (1/2) R, (canonicalFactor R (w-1/2) v)^(analyticOrderNatAt centeredXi w))
      * fixedCenterXi v := by
  have hfa := differentiable_fixedCenterXi.analyticAt v
  have hs (u : ℂ) : divisor fixedCenterXi (sphere 0 R) u = 0 := by
    by_cases hu : u ∈ sphere 0 R
    · have ha : AnalyticOnNhd ℂ fixedCenterXi (sphere 0 R) := fun z _ => differentiable_fixedCenterXi.analyticAt z
      rw [divisor_apply ha.meromorphicOn hu,
        (ha u hu).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr (hbd u hu)]
      rfl
    · exact Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hu
  have he := D.eq_smul_meromorphicTrailingCoeffAt_of_meromorphicOrderAt hv
    (hfa.meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr hfv) hR
  have hs0 : divisor fixedCenterXi (sphere 0 R) = 0 := by ext u; exact hs u
  have hp : (∏ᶠ i : ℂ, (v-i)^((-divisor fixedCenterXi (sphere 0 R)) i)) = 1 := by simp [hs0]
  rw [hp,mul_one,hfa.meromorphicTrailingCoeffAt_of_ne_zero hfv,smul_eq_mul,disk_factor_reindex hbd] at he
  exact he

end HilbertPolya.Weil
