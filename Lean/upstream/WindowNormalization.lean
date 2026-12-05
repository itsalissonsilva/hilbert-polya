import Formalism.SharpRestriction.RamificationFrobenius.TotientGaloisClasses.Window
import HilbertPolya.PrimeWindow

/-! Conductor-one normalization for the original arithmetic window theorem.
This module uses the names from the original tree, commit
40e56bab026552e089d7afcfeff08d2defb9c005. -/

open Formalism.HC
namespace HilbertPolya.Weil

theorem conductorOne_gm_eq_ramp (x : ℝ) : (Level.cyc PChar.one).Gm x = ramp x := by
  classical
  have empty : (Level.cyc PChar.one).Nt = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro ψ h
    obtain ⟨hne, hψ⟩ := Finset.mem_erase.mp h
    obtain ⟨χ, _, he⟩ := (Level.mem_ofSub _ _).mp hψ
    have hone : χ = 1 := DirichletCharacter.level_one χ
    exact hne (he.symm.trans (by rw [hone]; exact PChar.of_one 1))
  rw [Level.Gm, empty, Finset.sum_empty, add_zero]
  rfl

/-- The exponent loss and the lower cutoff are chosen independently.
The assertion about the availability of windows is a separate input. -/
theorem sparse_of_conductorOne_family_windows {d e₀ : ℝ} (he₀ : 0 < e₀)
    (families : ∀ e : ℝ, 0 < e → e < e₀ → ∃ W : Set ℝ, HasWindows W (3/2) ∧
      ∃ X : ℝ, ∀ x ≥ X, x ∈ W → (Level.cyc PChar.one).Gm x ≤ x ^ (1/2 + d*e)) :
    SparsePrimeWindows := by
  intro η hη Y
  let e := min (e₀/2) (η/(|d|+1))
  have hd : 0 < |d|+1 := by positivity
  have he : 0 < e := lt_min (by linarith) (div_pos hη hd)
  have hsmall : e < e₀ := lt_of_le_of_lt (min_le_left ..) (by linarith)
  have hlim : e * (|d|+1) ≤ η := (le_div_iff₀ hd).mp (min_le_right ..)
  have hde : d*e ≤ η := by nlinarith [mul_le_mul_of_nonneg_right (le_abs_self d) he.le]
  obtain ⟨W, hW, X, hb⟩ := families e he hsmall
  obtain ⟨Z, hZ, hI⟩ := hW (max (max Y 1) X)
  have hY := (le_max_left _ _).trans hZ
  refine ⟨Z, hY, fun x hx => ?_⟩
  rw [← conductorOne_gm_eq_ramp]
  exact (hb x ((le_max_right _ _).trans (hZ.trans hx.1)) (hI x hx.1 hx.2)).trans
    (Real.rpow_le_rpow_of_exponent_le ((le_max_right _ _).trans (hY.trans hx.1)) (by linarith))

end HilbertPolya.Weil

#print axioms HilbertPolya.Weil.conductorOne_gm_eq_ramp
#print axioms HilbertPolya.Weil.sparse_of_conductorOne_family_windows
