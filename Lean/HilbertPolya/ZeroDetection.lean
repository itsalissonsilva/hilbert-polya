import HilbertPolya.Detection
import HilbertPolya.Zeta
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

noncomputable section
namespace HilbertPolya.Weil

theorem centeredXi_zero_of_zeta_zero {s : ℂ} (hs : IsNontrivialZetaZero s) :
    centeredXi (s - 1 / 2) = 0 := by
  obtain ⟨hz, htrivial, h₁⟩ := hs
  have h₀ : s ≠ 0 := by
    rintro rfl
    norm_num [riemannZeta_zero] at hz
  have hΓ : Complex.Gammaℝ s ≠ 0 := by
    intro h
    obtain ⟨n, hn⟩ := Complex.Gammaℝ_eq_zero_iff.mp h
    cases n with
    | zero => exact h₀ (by simpa using hn)
    | succ n => exact htrivial ⟨n, by simpa [Nat.cast_succ, neg_mul] using hn⟩
  rw [riemannZeta_def_of_ne_zero h₀] at hz
  have hΛ := (div_eq_zero_iff.mp hz).resolve_right hΓ
  rw [completedRiemannZeta_eq] at hΛ
  have h₁s : 1 - s ≠ 0 := sub_ne_zero.mpr h₁.symm
  unfold centeredXi
  dsimp only
  rw [show 1 / 2 + (s - 1 / 2) = s by ring]
  apply (div_eq_zero_iff).mpr
  left
  field_simp [h₀, h₁s] at hΛ
  linear_combination -hΛ

theorem rh_of_windowTransfer (h : WindowTransfer) :
    RiemannHypothesis := by
  intro s hz ht h₁
  have hroot := centeredXi_zero_of_zeta_zero (s := s) ⟨hz, ht, h₁⟩
  have haxis := centeredXi_root_on_axis h hroot
  simpa [Complex.sub_re, sub_eq_zero] using haxis

end HilbertPolya.Weil
