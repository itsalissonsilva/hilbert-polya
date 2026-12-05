import HilbertPolya.Diagonal
import HilbertPolya.Dilations
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! Exact two-translate filters for synthesis at distinct real frequencies. -/

noncomputable section
open Filter Topology

namespace HilbertPolya

variable {ι : Type*}

private def cis (t : ℝ) := Complex.exp (Complex.I * (t : ℂ))
private theorem cis_norm (t : ℝ) : ‖cis t‖ = 1 := Complex.norm_exp_I_mul_ofReal t
private theorem cis_pi : cis Real.pi = -1 := by simpa [cis, mul_comm] using Complex.exp_pi_mul_I
private theorem cis_add (s t : ℝ) : cis (s + t) = cis s * cis t := by
  simp [cis, mul_add, Complex.exp_add]

private def phaseFilter (a : ι → ℝ) (i : ι) (t : ℝ) (x : HilbertSeq ι) : HilbertSeq ι :=
  (2 : ℂ)⁻¹ • (x + cis (t * a i) • dilation a t x)

private theorem phaseFilter_apply (a : ι → ℝ) (i : ι) (t : ℝ) (x : HilbertSeq ι) (k : ι) :
    phaseFilter a i t x k = (2 : ℂ)⁻¹ * (1 + cis (t * (a i - a k))) * x k := by
  have hf : cis (t * a i) * cis (-(t * a k)) = cis (t * (a i - a k)) := by
    rw [← cis_add]
    congr 1
    ring
  change (2 : ℂ)⁻¹ * (x k + cis (t * a i) * (dilation a t x k)) = _
  rw [dilation_apply, ← hf]
  unfold cis
  ring

private theorem phaseFilter_bound (a : ι → ℝ) (i : ι) (t : ℝ) (x : HilbertSeq ι) (k : ι) :
    ‖phaseFilter a i t x k‖ ≤ ‖x k‖ := by
  rw [phaseFilter_apply, norm_mul, norm_mul, norm_inv]
  have hh := norm_add_le (1 : ℂ) (cis (t * (a i - a k)))
  rw [norm_one, cis_norm] at hh
  calc
    _ ≤ ‖(2 : ℂ)‖⁻¹ * (1 + 1) * ‖x k‖ := by gcongr
    _ = _ := by norm_num

private theorem phaseFilter_fix (a : ι → ℝ) (i : ι) (t : ℝ) (x : HilbertSeq ι) :
    phaseFilter a i t x i = x i := by
  norm_num [phaseFilter_apply, cis]

/-- A finite sequence of filters fixes one coordinate, kills the other specified
coordinates exactly, and contracts each of the remaining coordinates. -/
theorem finite_dilation_filter (a : ι → ℝ) (ha : Function.Injective a)
    (W : Submodule ℂ (HilbertSeq ι))
    (hU : ∀ t x, x ∈ W → dilation a t x ∈ W) {x : HilbertSeq ι} (hx : x ∈ W)
    (i : ι) (s : Finset ι) :
    ∃ y ∈ W, y i = x i ∧ (∀ k ∈ s, k ≠ i → y k = 0) ∧ ∀ k, ‖y k‖ ≤ ‖x k‖ := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨x, hx, rfl, by simp, fun _ => le_rfl⟩
  | @insert j s _ ih =>
    obtain ⟨v, hv, hfix, hkill, hbound⟩ := ih
    by_cases hji : j = i
    · refine ⟨v, hv, hfix, ?_, hbound⟩
      intro k hk hki
      exact hkill k ((Finset.mem_insert.mp hk).resolve_left (fun hkj => hki (hkj.trans hji))) hki
    · let t := Real.pi / (a i - a j)
      have hpi : t * (a i - a j) = Real.pi := div_mul_cancel₀ _ (sub_ne_zero.mpr (ha.ne (Ne.symm hji)))
      refine ⟨phaseFilter a i t v, W.smul_mem _ (W.add_mem hv (W.smul_mem _ (hU t v hv))),
        (phaseFilter_fix _ _ _ _).trans hfix, ?_, fun k => (phaseFilter_bound _ _ _ _ k).trans (hbound k)⟩
      intro k hk hki
      rcases Finset.mem_insert.mp hk with rfl | hks
      · simp [phaseFilter_apply, hpi, cis_pi]
      · simp [phaseFilter_apply, hkill k hks hki]

/-- The closure of an invariant subspace contains the single-coordinate part of
each of its vectors. The Hilbert norm error is bounded by the norm of a finite tail. -/
theorem single_mem_closure_of_dilation {a : ι → ℝ} (ha : Function.Injective a)
    (W : Submodule ℂ (HilbertSeq ι)) (hU : ∀ t x, x ∈ W → dilation a t x ∈ W)
    {x : HilbertSeq ι} (hx : x ∈ W) (i : ι) [DecidableEq ι] :
    lp.single 2 i (x i) ∈ W.topologicalClosure := by
  change lp.single 2 i (x i) ∈ closure (W : Set (HilbertSeq ι))
  rw [Metric.mem_closure_iff]
  intro ε hε
  have ht := lp.hasSum_single (by norm_num : (2 : ENNReal) ≠ ⊤) x
  obtain ⟨s, hs⟩ := (Metric.tendsto_nhds.mp ht ε hε).exists
  obtain ⟨y, hy, hfix, hkill, hbound⟩ := finite_dilation_filter a ha W hU hx i s
  refine ⟨y, hy, ?_⟩
  rw [dist_eq_norm] at hs ⊢
  refine lt_of_le_of_lt (lp.norm_mono (by norm_num : (2 : ENNReal) ≠ 0) ?_) hs
  intro k
  have heval : (∑ j ∈ s, (lp.single 2 j (x j) : HilbertSeq ι)) k =
      if k ∈ s then x k else 0 := by
    simp only [lp.coeFn_sum, lp.coeFn_single, Finset.sum_apply, Finset.sum_pi_single]
  simp only [lp.coeFn_sub, Pi.sub_apply, heval]
  by_cases hki : k = i
  · subst k
    simp [hfix]
  · by_cases hk : k ∈ s
    · simp [lp.single_apply, hki, hk, hkill k hk hki]
    · simpa [lp.single_apply, hki, hk] using hbound k

/-- One nonzero sample per distinct frequency suffices for density under translations. -/
theorem dense_of_dilation_invariant {a : ι → ℝ} (ha : Function.Injective a)
    (W : Submodule ℂ (HilbertSeq ι)) (hU : ∀ t x, x ∈ W → dilation a t x ∈ W)
    (hn : ∀ i, ∃ x ∈ W, x i ≠ 0) : Dense (W : Set (HilbertSeq ι)) := by
  classical
  rw [Submodule.dense_iff_topologicalClosure_eq_top, eq_top_iff]
  intro x _
  apply W.isClosed_topologicalClosure.mem_of_tendsto (lp.hasSum_single (by norm_num : (2 : ENNReal) ≠ ⊤) x)
  apply Eventually.of_forall
  intro s
  apply W.topologicalClosure.sum_mem
  intro i _
  obtain ⟨v, hv, hi⟩ := hn i
  let c := x i / v i
  have hval : (c • v) i = x i := by
    change x i / v i * v i = x i
    exact div_mul_cancel₀ _ hi
  rw [← hval]
  exact single_mem_closure_of_dilation ha W hU (W.smul_mem c hv) i

end HilbertPolya
