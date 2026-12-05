import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The diagonal dilation group in logarithmic time. The frequency function is
arbitrary and real. Identifying it from the prime form is a separate theorem. -/

noncomputable section

open Filter Topology

namespace HilbertPolya

variable {ι : Type*}

private abbrev SeqSpace (ι : Type*) : Type _ := lp (fun _ : ι => ℂ) 2

private def phase (a t : ℝ) : ℂ := Complex.exp (Complex.I * ((-(t * a) : ℝ) : ℂ))

private theorem phase_norm (a t : ℝ) : ‖phase a t‖ = 1 := by
  simp [phase, Complex.norm_exp, Complex.mul_re]

private theorem phase_add (a s t : ℝ) : phase a (s + t) = phase a s * phase a t := by
  unfold phase
  rw [← Complex.exp_add]
  push_cast
  congr 1
  ring

private theorem phase_zero (a : ℝ) : phase a 0 = 1 := by simp [phase]

private def act (a : ι → ℝ) (t : ℝ) (x : SeqSpace ι) : SeqSpace ι :=
  ⟨fun i => phase (a i) t * x i, by
    apply memℓp_gen
    simpa only [norm_mul, phase_norm, one_mul] using
      (lp.memℓp x).summable (by norm_num : 0 < (2 : ENNReal).toReal)⟩

private theorem act_zero (a : ι → ℝ) (x : SeqSpace ι) : act a 0 x = x := by
  apply lp.ext
  funext i
  change phase (a i) 0 * x i = x i
  rw [phase_zero, one_mul]

private theorem act_add (a : ι → ℝ) (s t : ℝ) (x : SeqSpace ι) :
    act a (s+t) x = act a s (act a t x) := by
  apply lp.ext
  funext i
  change phase (a i) (s+t) * x i = phase (a i) s * (phase (a i) t * x i)
  rw [phase_add, mul_assoc]

/-- The unitary operator at logarithmic time `t`, with convention exp(−itA). -/
def dilation (a : ι → ℝ) (t : ℝ) : SeqSpace ι ≃ₗᵢ[ℂ] SeqSpace ι where
  toFun := act a t
  invFun := act a (-t)
  left_inv x := by rw [← act_add, neg_add_cancel, act_zero]
  right_inv x := by rw [← act_add, add_neg_cancel, act_zero]
  map_add' x y := by
    apply lp.ext
    funext i
    exact mul_add _ _ _
  map_smul' c x := by
    apply lp.ext
    funext i
    change phase (a i) t * (c * x i) = c * (phase (a i) t * x i)
    ring
  norm_map' x := by
    rw [lp.norm_eq_tsum_rpow (by norm_num : 0 < (2 : ENNReal).toReal),
      lp.norm_eq_tsum_rpow (by norm_num : 0 < (2 : ENNReal).toReal) x]
    simp [act, phase_norm]

theorem dilation_apply (a : ι → ℝ) (t : ℝ) (x : SeqSpace ι) (i : ι) :
    dilation a t x i = Complex.exp (Complex.I * ((-(t * a i) : ℝ) : ℂ)) * x i := rfl

@[simp] theorem dilation_zero (a : ι → ℝ) (x : SeqSpace ι) : dilation a 0 x = x :=
  act_zero a x

theorem dilation_add (a : ι → ℝ) (s t : ℝ) (x : SeqSpace ι) :
    dilation a (s + t) x = dilation a s (dilation a t x) :=
  act_add a s t x

private theorem tendsto_l2 {α : Type*} {l : Filter α} {v : α → SeqSpace ι}
    (b : ι → ℝ) (hs : Summable (fun i => b i ^ 2))
    (h : ∀ i, Tendsto (fun t => v t i) l (𝓝 0))
    (hb : ∀ᶠ t in l, ∀ i, ‖v t i‖ ≤ b i) : Tendsto v l (𝓝 0) := by
  have hsum : Tendsto (fun t => ∑' i, ‖v t i‖ ^ 2) l (𝓝 0) := by
    have hd := tendsto_tsum_of_dominated_convergence (g := fun _ : ι => (0 : ℝ))
      (𝓕 := l) (f := fun t i => ‖v t i‖ ^ 2) hs (fun i => by
        have hi : Tendsto (fun t => v t i) l (𝓝 (0 : ℂ)) := h i
        have hn : Tendsto (fun t => ‖(v t i : ℂ)‖) l (𝓝 (0 : ℝ)) :=
          (tendsto_zero_iff_norm_tendsto_zero (f := fun t => (v t i : ℂ))).mp hi
        simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0)] using hn.pow 2)
      (by
        filter_upwards [hb] with t ht i
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (ht i) 2)
    simpa using hd
  apply (tendsto_zero_iff_norm_tendsto_zero (f := v)).mpr
  have hroot := (Real.continuous_sqrt.tendsto 0).comp hsum
  simpa [lp.norm_eq_tsum_rpow (by norm_num : 0 < (2 : ENNReal).toReal),
    Real.sqrt_eq_rpow, Function.comp_def, one_div] using hroot

private theorem norm_summable (x : SeqSpace ι) :
    Summable (fun i => (2 * ‖x i‖) ^ 2) := by
  have h : Summable (fun i => ‖x i‖ ^ 2) := by
    simpa using (lp.memℓp x).summable (by norm_num : 0 < (2 : ENNReal).toReal)
  simpa [mul_pow] using h.mul_left (2 ^ 2)

/-- Strong continuity at every real time, for all vectors of the Hilbert space. -/
theorem continuous_dilation (a : ι → ℝ) (x : SeqSpace ι) :
    Continuous (fun t => dilation a t x) := by
  rw [continuous_iff_continuousAt]
  intro r
  apply tendsto_sub_nhds_zero_iff.mp
  apply tendsto_l2 (fun i => 2 * ‖x i‖) (norm_summable x)
  · intro i
    change Tendsto (fun t => phase (a i) t * x i - phase (a i) r * x i) (𝓝 r) (𝓝 0)
    have hc : Continuous (fun t => phase (a i) t * x i) := by unfold phase; fun_prop
    simpa using (hc.tendsto r).sub (tendsto_const_nhds (x := phase (a i) r * x i))
  · apply Eventually.of_forall
    intro t i
    change ‖phase (a i) t * x i - phase (a i) r * x i‖ ≤ 2 * ‖x i‖
    simpa [norm_mul, phase_norm, two_mul] using
      norm_sub_le (phase (a i) t * x i) (phase (a i) r * x i)

private theorem coordinate_derivative (a : ℝ) (z : ℂ) :
    HasDerivAt (fun t => phase a t * z) (-Complex.I * ((a : ℂ) * z)) 0 := by
  have hd := (((hasDerivAt_id ((0 : ℝ) : ℂ)).mul_const (a : ℂ)).neg.const_mul
    Complex.I).cexp.mul_const z
  simpa [phase, mul_assoc] using hd.comp_ofReal

private theorem slope_bound (a t : ℝ) (z : ℂ) (ht : t ≠ 0) :
    ‖t⁻¹ • (phase a t * z - z)‖ ≤ ‖(a : ℂ) * z‖ := by
  rw [show phase a t * z - z = (phase a t - 1) * z by ring, Complex.real_smul,
    norm_mul, Complex.norm_real, norm_inv, norm_mul, norm_mul, Complex.norm_real]
  have h : ‖phase a t - 1‖ ≤ ‖t‖ * ‖a‖ := by
    simpa [phase, norm_mul] using
      (Real.norm_exp_I_mul_ofReal_sub_one_le (x := -(t * a)))
  calc
    _ ≤ ‖t‖⁻¹ * ((‖t‖ * ‖a‖) * ‖z‖) := by gcongr
    _ = _ := by rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ (norm_ne_zero_iff.mpr ht), one_mul]

/-- The full strong derivative at zero exists with value −iy precisely on the
graph of multiplication by the real frequencies. This includes unbounded frequencies. -/
theorem hasDerivAt_dilation_iff (a : ι → ℝ) (x y : SeqSpace ι) :
    HasDerivAt (fun t => dilation a t x) (-Complex.I • y) 0 ↔
      ∀ i, y i = (a i : ℂ) * x i := by
  let q (t : ℝ) : SeqSpace ι := t⁻¹ • (dilation a t x - x)
  have hcoord (i : ι) : Tendsto (fun t => q t i) (𝓝[≠] 0)
      (𝓝 (-Complex.I * ((a i : ℂ) * x i))) := by
    change Tendsto (fun t : ℝ => t⁻¹ • (phase (a i) t * x i - x i)) _ _
    simpa only [zero_add, phase_zero, one_mul] using
      (coordinate_derivative (a i) (x i)).tendsto_slope_zero
  rw [hasDerivAt_iff_tendsto_slope_zero]
  simp only [zero_add, dilation_zero]
  change Tendsto q (𝓝[≠] 0) (𝓝 (-Complex.I • y)) ↔ _
  constructor
  · intro h i
    have hc : Continuous (fun v : SeqSpace ι => v i) :=
      (continuous_apply i).comp lp.uniformContinuous_coe.continuous
    have he := tendsto_nhds_unique (hc.continuousAt.tendsto.comp h) (hcoord i)
    change -Complex.I * y i = -Complex.I * ((a i : ℂ) * x i) at he
    exact mul_left_cancel₀ (neg_ne_zero.mpr Complex.I_ne_zero) he
  · intro hy
    apply tendsto_sub_nhds_zero_iff.mp
    apply tendsto_l2 (fun i => 2 * ‖y i‖) (norm_summable y)
    · intro i
      change Tendsto (fun t => q t i - (-Complex.I * y i)) _ (𝓝 0)
      apply tendsto_sub_nhds_zero_iff.mpr
      simpa only [hy i] using hcoord i
    · filter_upwards [self_mem_nhdsWithin] with t ht i
      change ‖t⁻¹ • (phase (a i) t * x i - x i) - (-Complex.I * y i)‖ ≤ 2 * ‖y i‖
      calc
        _ ≤ ‖t⁻¹ • (phase (a i) t * x i - x i)‖ + ‖-Complex.I * y i‖ := norm_sub_le _ _
        _ ≤ ‖(a i : ℂ) * x i‖ + ‖-Complex.I * y i‖ :=
          add_le_add (slope_bound (a i) t (x i) ht) le_rfl
        _ = 2 * ‖y i‖ := by rw [← hy i]; simp [two_mul]

end HilbertPolya
