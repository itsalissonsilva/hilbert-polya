import HilbertPolya.Diagonal
import HilbertPolya.Zeta
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-! # The bounded resolvent of the maximal diagonal operator -/

namespace HilbertPolya

variable {ι : Type*}

section Spectrum

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]

/-- The inverse of `z - A` exists on the whole space and is bounded.
The graph equivalence requires existence and uniqueness for every right-hand side. -/
def InPartialResolvent (A : H →ₗ.[ℂ] H) (z : ℂ) : Prop :=
  ∃ R : H →L[ℂ] H, ∀ b x : H,
    (x, z • x - b) ∈ A.graph ↔ x = R b

def partialSpectrum (A : H →ₗ.[ℂ] H) : Set ℂ :=
  {z | ¬ InPartialResolvent A z}

end Spectrum

private theorem coord_bound {m : ι → ℂ} {C : ℝ} (hC : 0 ≤ C)
    (hm : ∀ i, ‖m i‖ ≤ C) (x : HilbertSeq ι) (i : ι) :
    ‖m i * x i‖ ≤ ‖(((C : ℂ) • x : HilbertSeq ι) i)‖ := by
  change ‖m i * x i‖ ≤ ‖(C : ℂ) * x i‖
  simpa [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hC] using
    mul_le_mul_of_nonneg_right (hm i) (norm_nonneg (x i))

private noncomputable def multiplier (m : ι → ℂ) (C : ℝ) (hC : 0 ≤ C)
    (hm : ∀ i, ‖m i‖ ≤ C) : HilbertSeq ι →L[ℂ] HilbertSeq ι := by
  let F : HilbertSeq ι →ₗ[ℂ] HilbertSeq ι :=
    { toFun := fun x => ⟨fun i => m i * x i,
        (lp.memℓp ((C : ℂ) • x)).mono' (coord_bound hC hm x)⟩
      map_add' := fun x y => lp.ext (funext fun i => mul_add (m i) (x i) (y i))
      map_smul' := fun c x => lp.ext (funext fun i => mul_left_comm (m i) c (x i)) }
  refine F.mkContinuous C (fun x => ?_)
  calc
    ‖F x‖ ≤ ‖(C : ℂ) • x‖ := lp.norm_mono (by norm_num) (coord_bound hC hm x)
    _ = C * ‖x‖ := by
      rw [lp.norm_const_smul (by norm_num : (2 : ENNReal) ≠ 0)]
      simp [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hC]

theorem diagonal_resolvent_of_notMem_closure (a : ι → ℝ) {z : ℂ}
    (hz : z ∉ closure (Set.range fun i => (a i : ℂ))) :
    InPartialResolvent (diagonalOperator a) z := by
  rw [Metric.mem_closure_iff] at hz
  push Not at hz
  obtain ⟨r, hr, hdist⟩ := hz
  have sep (i : ι) : r ≤ ‖z - (a i : ℂ)‖ := by
    simpa [dist_eq_norm] using hdist (a i : ℂ) ⟨i, rfl⟩
  have hn (i : ι) : z - (a i : ℂ) ≠ 0 := norm_pos_iff.mp (hr.trans_le (sep i))
  have hb (i : ι) : ‖(z - (a i : ℂ))⁻¹‖ ≤ r⁻¹ := by
    rw [norm_inv]
    exact inv_anti₀ hr (sep i)
  refine ⟨multiplier (fun i => (z - (a i : ℂ))⁻¹) r⁻¹ (inv_nonneg.mpr hr.le) hb, ?_⟩
  intro b x
  rw [mem_diagonalOperator_graph]
  constructor
  · intro h
    apply lp.ext
    funext i
    change x i = (z - (a i : ℂ))⁻¹ * b i
    have hi := h i
    change z * x i - b i = (a i : ℂ) * x i at hi
    field_simp [hn i]
    linear_combination hi
  · intro hx i
    have hi := congrArg (fun w : HilbertSeq ι => w i) hx
    change x i = (z - (a i : ℂ))⁻¹ * b i at hi
    change z * x i - b i = (a i : ℂ) * x i
    rw [hi]
    field_simp [hn i]
    ring

theorem diagonal_not_resolvent_at_frequency (a : ι → ℝ) (i : ι) :
    ¬ InPartialResolvent (diagonalOperator a) (a i : ℂ) := by
  rintro ⟨R, hR⟩
  obtain ⟨x, hx, he⟩ := (diagonalOperator_eigenvalue_iff a (a i : ℂ)).mpr ⟨i, rfl⟩
  have hg : (x.val, (diagonalOperator a) x) ∈ (diagonalOperator a).graph := by
    rw [LinearPMap.mem_graph_iff]
    exact ⟨x, rfl, rfl⟩
  rw [he] at hg
  have := (hR 0 x.val).mp (by simpa only [sub_zero] using hg)
  exact hx (this.trans (map_zero R))

/-- Closed frequency range rules out continuous or residual spectrum elsewhere. -/
theorem diagonal_spectrum_of_isClosed_range (a : ι → ℝ)
    (ha : IsClosed (Set.range fun i => (a i : ℂ))) :
    partialSpectrum (diagonalOperator a) = Set.range (fun i => (a i : ℂ)) := by
  ext z
  constructor
  · intro hz
    by_contra h
    exact hz (diagonal_resolvent_of_notMem_closure a (by simpa only [ha.closure_eq] using h))
  · rintro ⟨i, rfl⟩
    exact diagonal_not_resolvent_at_frequency a i

theorem spectrum_lineOrdinates :
    partialSpectrum (diagonalOperator (fun t : lineOrdinates => (t : ℝ))) =
      Complex.ofReal '' lineOrdinates := by
  have hset : Set.range (fun t : lineOrdinates => ((t : ℝ) : ℂ)) =
      Complex.ofReal '' lineOrdinates := by
    ext z
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨t.val, t.property, rfl⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨⟨t, ht⟩, rfl⟩
  rw [← hset]
  apply diagonal_spectrum_of_isClosed_range
  rw [hset]
  exact Complex.isometry_ofReal.isClosedEmbedding.isClosedMap _ lineOrdinates_isClosed

end HilbertPolya
