import HilbertPolya.StrongGenerator
import HilbertPolya.WeakGenerator
import Mathlib.Analysis.Calculus.Deriv.Slope

noncomputable section
open Filter
open scoped Topology

namespace HilbertPolya.StrongGenerator

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (U : ℝ → H ≃ₗᵢ[ℂ] H) (hzero : ∀ x, U 0 x = x)
variable (hadd : ∀ s t x, U (s + t) x = U s (U t x))
variable (hcont : ∀ x, Continuous (fun t => U t x))

include hzero hadd hcont

theorem orbit_in_graph (x : H) (t : ℝ) :
    Rel U (orbitIntegral U x t) (Complex.I • (U t x - x)) := by
  change HasDerivAt _ ((-Complex.I) • (Complex.I • (U t x - x))) _
  simpa [smul_smul] using orbitIntegral_orbit_hasDerivAt U hzero hadd hcont x t

theorem dense_domain : Dense ((operator U).domain : Set H) := by
  intro x
  have ht := (orbitIntegral_hasDerivAt_zero U hzero hcont x).tendsto_slope_zero
  apply mem_closure_of_tendsto ht
  apply Eventually.of_forall
  intro t
  have hmem (s : ℝ) : orbitIntegral U x s ∈ (operator U).domain := by
    obtain ⟨a, ha, _⟩ := ((operator U).mem_graph_iff).mp
      ((mem_graph _ _ _).mpr (orbit_in_graph U hzero hadd hcont x s))
    change (a : H) = orbitIntegral U x s at ha
    rw [← ha]
    exact a.property
  exact (operator U).domain.smul_mem ((t⁻¹ : ℝ) : ℂ)
    ((operator U).domain.sub_mem (hmem (0 + t)) (hmem 0))

/-- Stone's theorem in the sign convention used by log translations.
Both inclusion directions use the maximal strong derivative graph. -/
theorem isSelfAdjoint : IsSelfAdjoint (operator U) := by
  apply LinearPMap.isSelfAdjoint_def.mpr
  apply LinearPMap.eq_of_eq_graph
  rw [LinearPMap.adjoint_graph_eq_graph_adjoint (T := operator U)
    (dense_domain U hzero hadd hcont)]
  apply SetLike.ext
  rintro ⟨y, z⟩
  simp only [Submodule.mem_adjoint_iff, mem_graph, sub_eq_zero]
  constructor
  · intro hweak
    exact hasDerivAt_of_weakOrbit U hzero hadd hcont y z
      (fun x t => hweak _ _ (orbit_in_graph U hzero hadd hcont x t))
  · intro hy x v hx
    exact symmetric U hzero hx hy

end HilbertPolya.StrongGenerator
