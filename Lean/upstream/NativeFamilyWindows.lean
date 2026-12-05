import Development.AutomorphicArithmetic.CharacterBoxes.ZeroFreeAllOfTopG

/-! This file targets the original Lean 4.33.1 arithmetic development. -/

namespace HilbertPolya.Original
open Formalism.HC Formalism.MainNotions Formalism.BasicNotions
open UpperTheory.Top GlobalTheory.EX

def ConductorOneFamilySupply : Prop :=
  ∃ d e₀ : ℝ, 0 < e₀ ∧ ∀ e : ℝ, 0 < e → e < e₀ →
    ∃ W : Set ℝ, HasWindows W (3/2) ∧
      ∃ X : ℝ, ∀ x ≥ X, x ∈ W → (Level.cyc PChar.one).Gm x ≤ x ^ (1/2 + d*e)

theorem conductorOneFamilySupply_of_top
    (top : TopG) (host : HostExW (3/2) (GChi PChar.one).req) :
    ConductorOneFamilySupply := by
  obtain ⟨eD, eL, e₀, hpos, hfam⟩ :=
    top (3/2) (GChi PChar.one) (by norm_num) host (hypV_of_cls PChar.one (3/2))
  refine ⟨eD+eL+7, e₀, hpos, fun e he hsmall => ?_⟩
  obtain ⟨Fm, hcls, htied⟩ := hfam e he hsmall
  obtain ⟨X, hX⟩ := UpperTheory.Comparison₂.level_gm_le_on_family_scales
    (Level.cyc PChar.one) eD eL e he Fm (eFamC_of_cls PChar.one _ Fm hcls) htied
  exact ⟨Fm.toFamCore.Win, (windows_iff _ _).mp hcls.1, X, hX⟩

end HilbertPolya.Original

#check UpperTheory.Comparison₂.level_gm_le_on_family_scales
#print axioms UpperTheory.Comparison₂.level_gm_le_on_family_scales
#print HilbertPolya.Original.conductorOneFamilySupply_of_top
#print axioms HilbertPolya.Original.conductorOneFamilySupply_of_top
