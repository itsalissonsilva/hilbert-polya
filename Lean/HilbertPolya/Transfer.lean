import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Complex.LocallyUniformLimit

/-! Local consequence of the two analytic identities (7) and (8) of Log 55.
The cutoff sequence may be chosen separately for each open disk. -/
noncomputable section
open Filter
open scoped Topology

namespace HilbertPolya

/-- A locally uniform holomorphic limit preserves a common lower bound on
the vanishing order. This also applies if some approximants vanish identically. -/
theorem order_le_of_locallyUniform {G : ℕ → ℂ → ℂ} {E : ℂ → ℂ}
    {U : Set ℂ} (hU : IsOpen U) {w : ℂ} (hw : w ∈ U)
    (hG : ∀ n, Differentiable ℂ (G n))
    (hlim : TendstoLocallyUniformlyOn G E atTop U)
    (m : ℕ) (hm : ∀ n, (m : ℕ∞) ≤ analyticOrderAt (G n) w) :
    (m : ℕ∞) ≤ analyticOrderAt E w := by
  have hjets (k : ℕ) : TendstoLocallyUniformlyOn
      (fun n => iteratedDeriv k (G n)) (iteratedDeriv k E) atTop U := by
    induction k with
    | zero => simpa using hlim
    | succ k ih =>
      simp only [iteratedDeriv_succ]
      apply ih.deriv _ hU
      apply Eventually.of_forall
      intro n z _
      rw [iteratedDeriv_eq_iterate]
      exact (((hG n).analyticAt z).iterated_deriv k).differentiableAt.differentiableWithinAt
  have he := hlim.differentiableOn (Eventually.of_forall fun n => (hG n).differentiableOn) hU
  apply (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (he.analyticAt (hU.mem_nhds hw))).mpr
  intro k hk
  have hzero (n : ℕ) : iteratedDeriv k (G n) w = 0 :=
    (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero ((hG n).analyticAt w)).mp (hm n) k hk
  have hseq := (hjets k).tendsto_at hw
  simp only [hzero] at hseq
  exact tendsto_nhds_unique hseq tendsto_const_nhds

/-- At a zero of any finite positive order of M, (7) and (8) force the
test multiplier J to vanish. No zero exclusion enters the assumptions. -/
theorem transfer_forces_test_zero {M J E₀ : ℂ → ℂ} {F : ℕ → ℂ → ℂ}
    {U : Set ℂ} (hU : IsOpen U) {w : ℂ} (hw : w ∈ U)
    (hM : Differentiable ℂ M) (hF : ∀ n, Differentiable ℂ (F n))
    (hJ : AnalyticAt ℂ J w) (hE₀ : AnalyticAt ℂ E₀ w)
    (hlim : TendstoLocallyUniformlyOn (fun n => M * F n)
      (J * deriv M + M * E₀) atTop U)
    (m : ℕ) (hroot : analyticOrderAt M w = (m : ℕ∞) + 1) : J w = 0 := by
  have hMw := hM.analyticAt w
  have hlower (f : ℂ → ℂ) (hf : AnalyticAt ℂ f w) :
      ((m + 1 : ℕ) : ℕ∞) ≤ analyticOrderAt (M * f) w := by
    rw [analyticOrderAt_mul hMw hf, hroot, Nat.cast_add, Nat.cast_one]
    exact le_self_add
  have hE := order_le_of_locallyUniform hU hw (fun n => hM.mul (hF n))
    hlim (m + 1) (fun n => hlower _ ((hF n).analyticAt w))
  by_contra hne
  have hjd : analyticOrderAt (J * deriv M) w = (m : ℕ∞) := by
    rw [analyticOrderAt_mul hJ hMw.deriv, hJ.analyticOrderAt_eq_zero.mpr hne,
      zero_add, analyticOrderAt_deriv_of_pos hMw hroot]
  have hlt : analyticOrderAt (J * deriv M) w < analyticOrderAt (M * E₀) w := by
    rw [hjd]
    exact lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self m) (hlower _ hE₀)
  rw [analyticOrderAt_add_eq_left_of_lt hlt, hjd] at hE
  exact (Nat.not_succ_le_self m) (by exact_mod_cast hE)

end HilbertPolya
