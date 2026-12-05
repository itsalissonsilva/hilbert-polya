import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.LinearPMap
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.LinearCombination

noncomputable section

namespace HilbertPolya
namespace StrongGenerator

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable (U : ℝ → H ≃ₗᵢ[ℂ] H)

/-- The generator convention is U(t) = exp(-itD). -/
def Rel (x y : H) : Prop := HasDerivAt (fun t : ℝ => U t x) ((-Complex.I) • y) 0

theorem single_valued {x y z : H} (hy : Rel U x y) (hz : Rel U x z) : y = z :=
  (smul_right_injective _ (neg_ne_zero.mpr Complex.I_ne_zero)) (hy.unique hz)

def graph : Submodule ℂ (H × H) where
  carrier := {p | Rel U p.1 p.2}
  zero_mem' := by
    simpa [Rel] using (hasDerivAt_const (0 : ℝ) (0 : H))
  add_mem' := by
    intro p q hp hq
    change Rel U p.1 p.2 at hp
    change Rel U q.1 q.2 at hq
    change HasDerivAt (fun t => U t (p.1 + q.1)) ((-Complex.I) • (p.2 + q.2)) 0
    simpa only [map_add, smul_add, Pi.add_def] using HasDerivAt.add hp hq
  smul_mem' := by
    intro c p hp
    change Rel U p.1 p.2 at hp
    change HasDerivAt (fun t => U t (c • p.1)) ((-Complex.I) • (c • p.2)) 0
    simpa only [map_smul, Pi.smul_def, smul_comm c (-Complex.I)] using HasDerivAt.const_smul c hp

/-- The maximal strong generator as a partially defined complex linear map. -/
def operator : H →ₗ.[ℂ] H := (graph U).toLinearPMap

theorem mem_graph (x y : H) : (x, y) ∈ (operator U).graph ↔ Rel U x y := by
  unfold operator
  rw [Submodule.toLinearPMap_graph_eq]
  · rfl
  · rintro ⟨u, v⟩ hv (hu : u = 0)
    subst u
    exact single_valued U hv (show Rel U 0 0 from (graph U).zero_mem)

theorem symmetric (hzero : ∀ x, U 0 x = x) {x x' y y' : H}
    (hx : Rel U x x') (hy : Rel U y y') : inner ℂ x' y = inner ℂ x y' := by
  have hd := HasDerivAt.inner ℂ hx hy
  simp only [LinearIsometryEquiv.inner_map_map, hzero, inner_smul_right, inner_smul_left] at hd
  have he := hd.unique (hasDerivAt_const (0 : ℝ) (inner ℂ x y))
  simp at he
  apply mul_left_cancel₀ Complex.I_ne_zero
  linear_combination he

end StrongGenerator
end HilbertPolya
