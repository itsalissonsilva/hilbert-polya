import HilbertPolya.ZeroDetection

noncomputable section
open Complex Filter Topology

namespace HilbertPolya.Weil

def axisPoint (t : ℝ) : ℂ := (t : ℂ) * Complex.I

@[simp] theorem axisPoint_im (t : ℝ) : (axisPoint t).im = t := by simp [axisPoint]

@[simp] theorem axisPoint_neg (t : ℝ) : axisPoint (-t) = -axisPoint t := by simp [axisPoint]

theorem shift_pointOnLine (t : ℝ) : pointOnLine t - 1 / 2 = axisPoint t := by
  apply Complex.ext <;> simp [pointOnLine, axisPoint]

private def factor (s : ℂ) := (2 * (Gammaℝ s)⁻¹) / (s * (s - 1))

private theorem zeta_eq_factor_xi {s : ℂ} (h : 0 < s.re) (h₁ : s ≠ 1) :
    riemannZeta s = factor s * centeredXi (s - 1 / 2) := by
  have h₀ : s ≠ 0 := by rintro rfl; simp at h
  have hΓ := Gammaℝ_ne_zero_of_re_pos h
  rw [riemannZeta_def_of_ne_zero h₀, completedRiemannZeta_eq]
  unfold centeredXi factor
  dsimp only
  rw [show 1 / 2 + (s - 1 / 2) = s by ring]
  field_simp [h₀, hΓ, sub_ne_zero.mpr h₁, sub_ne_zero.mpr h₁.symm]
  ring

private theorem re_pointOnLine_pos (t : ℝ) : 0 < (pointOnLine t).re := by
  norm_num [pointOnLine]

private theorem factor_ne_zero (t : ℝ) : factor (pointOnLine t) ≠ 0 := by
  have h₀ : pointOnLine t ≠ 0 := by
    intro he
    simpa [he] using re_pointOnLine_pos t
  exact div_ne_zero (mul_ne_zero two_ne_zero
    (inv_ne_zero (Gammaℝ_ne_zero_of_re_pos (re_pointOnLine_pos t))))
    (mul_ne_zero h₀ (sub_ne_zero.mpr (pointOnLine_ne_one t)))

theorem centeredXi_axis_iff (t : ℝ) : centeredXi (axisPoint t) = 0 ↔ t ∈ lineOrdinates := by
  change _ ↔ riemannZeta (pointOnLine t) = 0
  rw [zeta_eq_factor_xi (re_pointOnLine_pos t) (pointOnLine_ne_one t), shift_pointOnLine,
    mul_eq_zero]
  simp [factor_ne_zero]

/-- Multiplication by the nonvanishing local factor and translation preserve
the complex order of vanishing, including at a multiple zero. -/
theorem centeredXi_axis_multiplicity (t : lineOrdinates) :
    analyticOrderNatAt centeredXi (axisPoint t) = zeroMultiplicity t := by
  let p := pointOnLine t
  have hp : 0 < p.re := re_pointOnLine_pos t
  have hp₁ : p ≠ 1 := pointOnLine_ne_one t
  have hp₀ : p ≠ 0 := by intro h; simp [h] at hp
  have hg : AnalyticAt ℂ factor p := by
    unfold factor
    exact (analyticAt_const.mul (differentiable_Gammaℝ_inv.analyticAt p)).div
      (analyticAt_id.mul (analyticAt_id.sub analyticAt_const))
      (mul_ne_zero hp₀ (sub_ne_zero.mpr hp₁))
  let b : ℂ → ℂ := fun s => s - 1 / 2
  have hb : HasDerivAt b 1 p := (hasDerivAt_id p).sub_const _
  have hloc : riemannZeta =ᶠ[𝓝 p] factor * (centeredXi ∘ b) := by
    filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds hp,
      isOpen_compl_singleton.mem_nhds (show p ∈ ({1}ᶜ : Set ℂ) from hp₁)] with s hs hs₁
    exact zeta_eq_factor_xi hs hs₁
  have hbA : AnalyticAt ℂ b p := analyticAt_id.sub analyticAt_const
  have hr := analyticOrderAt_congr hloc
  rw [analyticOrderAt_mul hg ((differentiable_centeredXi.analyticAt _).comp hbA),
    hg.analyticOrderAt_eq_zero.mpr (factor_ne_zero t), zero_add,
    analyticOrderAt_comp_of_deriv_ne_zero hbA (by rw [hb.deriv]; exact one_ne_zero)] at hr
  change analyticOrderAt riemannZeta p = analyticOrderAt centeredXi (pointOnLine t - 1 / 2) at hr
  rw [shift_pointOnLine] at hr
  exact congrArg ENat.toNat hr.symm

def axisRootIndex (t : lineOrdinates) : {w : ℂ // centeredXi w = 0} :=
  ⟨axisPoint t, (centeredXi_axis_iff t).mpr t.property⟩

theorem axisRootIndex_injective : Function.Injective axisRootIndex := by
  intro a b h
  apply Subtype.ext
  simpa [axisRootIndex] using congrArg (fun w : {z : ℂ // centeredXi z = 0} => w.val.im) h

theorem offAxis_of_notMem_range {w : {w : ℂ // centeredXi w = 0}}
    (h : w ∉ Set.range axisRootIndex) : w.val.re ≠ 0 := by
  intro hw
  have he : axisPoint w.val.im = w.val := by
    apply Complex.ext <;> simp [axisPoint, hw]
  have ht : w.val.im ∈ lineOrdinates := (centeredXi_axis_iff _).mp (by rw [he]; exact w.property)
  exact h ⟨⟨_, ht⟩, Subtype.ext he⟩

private theorem neg_mem_line {t : ℝ} (ht : t ∈ lineOrdinates) : -t ∈ lineOrdinates := by
  apply (centeredXi_axis_iff _).mp
  rw [axisPoint_neg, centeredXi_neg]
  exact (centeredXi_axis_iff _).mpr ht

def negOrdinate : lineOrdinates ≃ lineOrdinates where
  toFun t := ⟨-t.val, neg_mem_line t.property⟩
  invFun t := ⟨-t.val, neg_mem_line t.property⟩
  left_inv t := Subtype.ext (neg_neg t.val)
  right_inv t := Subtype.ext (neg_neg t.val)

theorem zeroMultiplicity_negOrdinate (t : lineOrdinates) :
    zeroMultiplicity (negOrdinate t) = zeroMultiplicity t := by
  rw [← centeredXi_axis_multiplicity, ← centeredXi_axis_multiplicity t]
  change analyticOrderNatAt centeredXi (axisPoint (-t.val)) = _
  rw [axisPoint_neg]
  have hev : (centeredXi ∘ (fun z : ℂ => -z)) = centeredXi :=
    funext centeredXi_neg
  have hn : HasDerivAt (fun z : ℂ => -z) (-1) (axisPoint t) := (hasDerivAt_id _).neg
  have h := analyticOrderAt_comp_of_deriv_ne_zero (f := centeredXi) (g := fun z : ℂ => -z)
    (analyticAt_id.neg : AnalyticAt ℂ (fun z : ℂ => -z) (axisPoint t))
    (by rw [hn.deriv]; exact neg_ne_zero.mpr one_ne_zero)
  rw [hev] at h
  exact congrArg ENat.toNat h.symm

end HilbertPolya.Weil
