import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Tactic.Linarith

/-! Completion of a translation-invariant positive semidefinite form.
The input space may have null vectors. No spectral coordinates enter here. -/

noncomputable section

open UniformSpace
open scoped Topology

namespace HilbertPolya
namespace FormCompletion

variable {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The canonical map into the separated Hilbert completion. -/
abbrev embed : E →ₗ[ℂ] Completion E :=
  (Completion.toComplₗᵢ : E →ₗᵢ[ℂ] Completion E).toLinearMap

theorem embed_dense : DenseRange (embed (E := E)) :=
  Completion.denseRange_coe

theorem inner_embed (f g : E) :
    inner ℂ (embed f) (embed g) = inner ℂ f g :=
  Completion.inner_coe f g

theorem embed_eq_zero_iff (f : E) : embed f = 0 ↔ ‖f‖ = 0 := by
  rw [← norm_eq_zero (E := Completion E)]
  exact Iff.of_eq (congrArg (· = 0) (Completion.norm_coe f))

/-- Extension of a norm-preserving linear automorphism of the test space. -/
def extend (T : E ≃ₗ[ℂ] E) (hT : ∀ f, ‖T f‖ = ‖f‖) :
    Completion E ≃ₗᵢ[ℂ] Completion E :=
  T.extendOfIsometry embed embed embed_dense embed_dense
    (fun f => by simpa only [embed, LinearIsometry.coe_toLinearMap,
      LinearIsometry.norm_map] using hT f)

@[simp] theorem extend_embed (T : E ≃ₗ[ℂ] E) (hT : ∀ f, ‖T f‖ = ‖f‖) (f : E) :
    extend T hT (embed f) = embed (T f) := by
  apply LinearEquiv.extendOfIsometry_eq

variable (T : ℝ → E ≃ₗ[ℂ] E) (hT : ∀ t f, ‖T t f‖ = ‖f‖)

theorem extend_zero (hzero : ∀ f, T 0 f = f) (x : Completion E) :
    extend (T 0) (hT 0) x = x := by
  refine Completion.induction_on x (isClosed_eq (extend _ _).continuous continuous_id) ?_
  intro f
  change extend _ _ (embed f) = embed f
  rw [extend_embed, hzero]

theorem extend_add (hadd : ∀ s t f, T (s + t) f = T s (T t f))
    (s t : ℝ) (x : Completion E) :
    extend (T (s + t)) (hT (s + t)) x =
      extend (T s) (hT s) (extend (T t) (hT t) x) := by
  refine Completion.induction_on x (isClosed_eq (extend _ _).continuous
    ((extend _ _).continuous.comp (extend _ _).continuous)) ?_
  intro f
  change extend _ _ (embed f) = extend _ _ (extend _ _ (embed f))
  simp only [extend_embed, hadd]

/-- Orbit continuity on tests extends to every vector, including limits of
arbitrary near-null combinations. The estimate uses only the isometries. -/
theorem continuous_orbit (hcont : ∀ f, Continuous (fun t => T t f))
    (x : Completion E) : Continuous (fun t => extend (T t) (hT t) x) := by
  apply Metric.continuous_iff.mpr
  intro t ε hε
  obtain ⟨f, hf⟩ := (embed_dense (E := E)).exists_dist_lt x
    (show 0 < ε / 3 by linarith)
  obtain ⟨δ, hδ, hclose⟩ := Metric.continuous_iff.mp (hcont f) t (ε / 3) (by linarith)
  refine ⟨δ, hδ, ?_⟩
  intro s hs
  have hmid : dist (extend (T s) (hT s) (embed f)) (extend (T t) (hT t) (embed f)) < ε / 3 := by
    rw [extend_embed, extend_embed]
    simpa only [embed, LinearIsometry.coe_toLinearMap, LinearIsometry.dist_map]
      using hclose s hs
  calc
    dist (extend (T s) (hT s) x) (extend (T t) (hT t) x)
      ≤ dist (extend (T s) (hT s) x) (extend (T s) (hT s) (embed f)) +
        dist (extend (T s) (hT s) (embed f)) (extend (T t) (hT t) (embed f)) +
        dist (extend (T t) (hT t) (embed f)) (extend (T t) (hT t) x) :=
      dist_triangle4 _ _ _ _
    _ < ε := by simp only [LinearIsometryEquiv.dist_map]; linarith [dist_comm x (embed f)]

end FormCompletion
end HilbertPolya
