import HilbertPolya.Dilations
import HilbertPolya.Resolvent
import HilbertPolya.StrongGenerator
import Mathlib.Analysis.Calculus.Deriv.Comp

noncomputable section
namespace HilbertPolya

variable {H K : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    [NormedAddCommGroup K] [NormedSpace ℂ K]

/-- An intertwining isometry preserves the complete, bounded inverse of z-A. -/
theorem resolvent_of_intertwining
    (A : H →ₗ.[ℂ] H) (B : K →ₗ.[ℂ] K) (e : H ≃ₗᵢ[ℂ] K)
    (h : ∀ x y, (x, y) ∈ A.graph ↔ (e x, e y) ∈ B.graph)
    {z : ℂ} (hz : InPartialResolvent B z) : InPartialResolvent A z := by
  obtain ⟨R, hR⟩ := hz
  refine ⟨e.symm.toLinearIsometry.toContinuousLinearMap.comp
    (R.comp e.toLinearIsometry.toContinuousLinearMap), ?_⟩
  intro b x
  change _ ↔ x = e.symm (R (e b))
  rw [h, map_sub, map_smul, hR]
  exact e.toEquiv.eq_symm_apply.symm

theorem spectrum_of_intertwining
    (A : H →ₗ.[ℂ] H) (B : K →ₗ.[ℂ] K) (e : H ≃ₗᵢ[ℂ] K)
    (h : ∀ x y, (x, y) ∈ A.graph ↔ (e x, e y) ∈ B.graph) :
    partialSpectrum A = partialSpectrum B := by
  ext z
  apply not_congr
  constructor
  · apply resolvent_of_intertwining B A e.symm
    intro x y
    simpa using (h (e.symm x) (e.symm y)).symm
  · exact resolvent_of_intertwining A B e h

section Generator
variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] {ι : Type*}

private theorem map_orbit_deriv [NormedSpace ℝ H] [NormedSpace ℝ K]
    [IsScalarTower ℝ ℂ H] [IsScalarTower ℝ ℂ K]
    (e : H ≃ₗᵢ[ℂ] K) {f : ℝ → H} {y : H}
    (h : HasDerivAt f ((-Complex.I) • y) 0) :
    HasDerivAt (fun t => e (f t)) ((-Complex.I) • e y) 0 := by
  let L := e.toLinearIsometry.toContinuousLinearMap.restrictScalars ℝ
  have hd := L.hasFDerivAt.comp_hasDerivAt 0 h
  change HasDerivAt (fun t => e (f t)) (e ((-Complex.I) • y)) 0 at hd
  simpa only [map_smul] using hd

/-- Identifies an intrinsically defined derivative graph after diagonalization
of the group. There is no self-adjointness assumption on the generator. -/
theorem generator_graph_in_coordinates (U : ℝ → G ≃ₗᵢ[ℂ] G)
    (a : ι → ℝ) (e : G ≃ₗᵢ[ℂ] HilbertSeq ι)
    (h : ∀ t x, e (U t x) = dilation a t (e x)) (x y : G) :
    (x, y) ∈ (StrongGenerator.operator U).graph ↔
      (e x, e y) ∈ (diagonalOperator a).graph := by
  rw [StrongGenerator.mem_graph, mem_diagonalOperator_graph]
  change StrongGenerator.Rel U x y ↔ ∀ i, (e y) i = (a i : ℂ) * (e x) i
  rw [← hasDerivAt_dilation_iff]
  constructor
  · intro hxy
    simpa only [h] using map_orbit_deriv e hxy
  · intro hxy
    have hback := map_orbit_deriv e.symm hxy
    simpa only [StrongGenerator.Rel, ← h, LinearIsometryEquiv.symm_apply_apply] using hback

end Generator
end HilbertPolya
