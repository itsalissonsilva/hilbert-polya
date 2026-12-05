import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.InnerProductSpace.LinearPMap

/-! The maximal real multiplication operator on a complex sequence Hilbert space. -/

namespace HilbertPolya

open Filter Topology

noncomputable abbrev HilbertSeq (ι : Type*) := lp (fun _ : ι => ℂ) 2

variable {ι : Type*}

/-- The graph of maximal multiplication by a real frequency function. -/
def DiagonalGraph (a : ι → ℝ) (x y : HilbertSeq ι) : Prop :=
  ∀ i, y i = (a i : ℂ) * x i

theorem DiagonalGraph.unique {a : ι → ℝ} {x y z : HilbertSeq ι}
    (hy : DiagonalGraph a x y) (hz : DiagonalGraph a x z) : y = z :=
  lp.ext (funext fun i => (hy i).trans (hz i).symm)

/-- A vector lies in the domain precisely when its coordinatewise product is in ℓ². -/
noncomputable def diagonalDomain (a : ι → ℝ) : Submodule ℂ (HilbertSeq ι) where
  carrier := {x | ∃ y, DiagonalGraph a x y}
  zero_mem' := ⟨0, by intro i; exact (mul_zero (a i : ℂ)).symm⟩
  add_mem' := by
    rintro x z ⟨y, hy⟩ ⟨w, hw⟩
    exact ⟨y + w, fun i => by change y i + w i = _ * (x i + z i); rw [hy i, hw i, mul_add]⟩
  smul_mem' := by
    rintro c x ⟨y, hy⟩
    exact ⟨c • y, fun i => by change c * y i = _ * (c * x i); rw [hy i, mul_left_comm]⟩

theorem mem_diagonalDomain_iff {a : ι → ℝ} {x : HilbertSeq ι} :
    x ∈ diagonalDomain a ↔ Memℓp (fun i => (a i : ℂ) * x i) 2 := by
  constructor
  · rintro ⟨y, hy⟩
    simpa only [← funext hy] using lp.memℓp y
  · intro h
    exact ⟨⟨_, h⟩, fun _ => rfl⟩

/-- The operator has the full square-summability domain, including for unbounded frequencies. -/
noncomputable def diagonal (a : ι → ℝ) : diagonalDomain a →ₗ[ℂ] HilbertSeq ι where
  toFun x := ⟨fun i => (a i : ℂ) * x.val i, mem_diagonalDomain_iff.mp x.property⟩
  map_add' x z := by
    apply lp.ext
    funext i
    exact mul_add (a i : ℂ) (x.val i) (z.val i)
  map_smul' c x := by
    apply lp.ext
    funext i
    exact mul_left_comm (a i : ℂ) c (x.val i)

@[simp] theorem diagonal_apply (a : ι → ℝ) (x : diagonalDomain a) (i : ι) :
    diagonal a x i = (a i : ℂ) * x.val i := rfl

theorem diagonalGraph_single [DecidableEq ι] (a : ι → ℝ) (i : ι) (c : ℂ) :
    DiagonalGraph a (lp.single 2 i c) (lp.single 2 i ((a i : ℂ) * c)) := by
  intro j
  by_cases h : j = i
  · subst j
    simp
  · simp [lp.single_apply, h]

theorem dense_diagonalDomain (a : ι → ℝ) : Dense (diagonalDomain a : Set (HilbertSeq ι)) := by
  classical
  intro x
  apply mem_closure_of_tendsto (lp.hasSum_single (by norm_num : (2 : ENNReal) ≠ ⊤) x)
  apply Filter.Eventually.of_forall
  intro s
  apply (diagonalDomain a).sum_mem
  intro i _
  exact ⟨_, diagonalGraph_single a i (x i)⟩

/-- Equality with the Hilbert-space adjoint graph, tested on the entire maximal domain.
The reverse implication uses each individual coordinate vector in the domain. -/
theorem diagonal_selfAdjoint (a : ι → ℝ) (u v : HilbertSeq ι) :
    DiagonalGraph a u v ↔
      ∀ x y : HilbertSeq ι, DiagonalGraph a x y → inner ℂ y u = inner ℂ x v := by
  constructor
  · intro hu x y hx
    rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
    apply tsum_congr
    intro i
    simp [RCLike.inner_apply, hx i, hu i, mul_left_comm, mul_assoc]
  · classical
    intro h i
    have hi := h _ _ (diagonalGraph_single a i 1)
    rw [lp.inner_single_left, lp.inner_single_left] at hi
    simpa [RCLike.inner_apply, mul_comm] using hi.symm

/-- The densely defined, possibly unbounded operator in mathlib's partial-map API. -/
noncomputable def diagonalOperator (a : ι → ℝ) : HilbertSeq ι →ₗ.[ℂ] HilbertSeq ι :=
  ⟨diagonalDomain a, diagonal a⟩

theorem mem_diagonalOperator_graph {a : ι → ℝ} {u v : HilbertSeq ι} :
    (u, v) ∈ (diagonalOperator a).graph ↔ DiagonalGraph a u v := by
  rw [LinearPMap.mem_graph_iff]
  constructor
  · rintro ⟨w, rfl, rfl⟩
    intro i
    rfl
  · intro h
    exact ⟨⟨u, ⟨v, h⟩⟩, rfl, lp.ext (funext fun i => (h i).symm)⟩

theorem diagonalOperator_isSelfAdjoint (a : ι → ℝ) : IsSelfAdjoint (diagonalOperator a) := by
  apply LinearPMap.isSelfAdjoint_def.mpr
  apply LinearPMap.eq_of_eq_graph
  rw [LinearPMap.adjoint_graph_eq_graph_adjoint (T := diagonalOperator a) (dense_diagonalDomain a)]
  apply SetLike.ext
  rintro ⟨u, v⟩
  simp only [Submodule.mem_adjoint_iff, mem_diagonalOperator_graph, sub_eq_zero]
  exact (diagonal_selfAdjoint a u v).symm

/-- Every frequency gives an eigenvector, and every nonzero eigenvector has a
nonzero coordinate at a matching frequency. No discreteness hypothesis is needed. -/
theorem diagonalOperator_eigenvalue_iff (a : ι → ℝ) (z : ℂ) :
    (∃ x : (diagonalOperator a).domain, (x : HilbertSeq ι) ≠ 0 ∧
      diagonalOperator a x = z • (x : HilbertSeq ι)) ↔ ∃ i, (a i : ℂ) = z := by
  classical
  constructor
  · rintro ⟨x, hx, he⟩
    obtain ⟨i, hi⟩ : ∃ i, x.val i ≠ 0 := by
      by_contra! hall
      exact hx (lp.ext (funext hall))
    refine ⟨i, mul_right_cancel₀ hi ?_⟩
    exact congrArg (fun y : HilbertSeq ι => y i) he
  · rintro ⟨i, rfl⟩
    let x : HilbertSeq ι := lp.single 2 i 1
    have hg := diagonalGraph_single a i 1
    refine ⟨⟨x, ⟨_, hg⟩⟩, ?_, ?_⟩
    · intro hx
      have hi : x i = (0 : ℂ) := congrArg (fun w : HilbertSeq ι => w i) hx
      exact one_ne_zero ((lp.single_apply_self (E := fun _ : ι => ℂ) 2 i 1).symm.trans hi)
    · apply lp.ext
      funext j
      change (a j : ℂ) * x j = (a i : ℂ) * x j
      by_cases h : j = i
      · rw [h]
      · rw [show x j = 0 from lp.single_apply_ne 2 i 1 h, mul_zero, mul_zero]

/-- Indexing distinct real frequencies gives a single coordinate line per eigenspace. -/
theorem diagonal_eigenvector_single [DecidableEq ι] {a : ι → ℝ} (ha : Function.Injective a)
    (i : ι) {x : HilbertSeq ι} (hx : DiagonalGraph a x ((a i : ℂ) • x)) :
    x = lp.single 2 i (x i) := by
  apply lp.ext
  funext j
  by_cases h : j = i
  · subst j
    exact (lp.single_apply_self (E := fun _ : ι => ℂ) 2 i (x i)).symm
  · rw [lp.single_apply_ne _ _ _ h]
    by_contra hn
    have hj : (a i : ℂ) * x j = (a j : ℂ) * x j := hx j
    exact h (ha (congrArg Complex.re (mul_right_cancel₀ hn hj).symm))

end HilbertPolya
