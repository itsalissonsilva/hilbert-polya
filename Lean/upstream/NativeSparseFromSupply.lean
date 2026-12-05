import NativeFamilyWindows
import WindowNormalization

namespace HilbertPolya.Original
open Formalism.HC Formalism.BasicNotions Formalism.MainNotions GlobalTheory.EX UpperTheory.Top

/-- The precise upstream family proposition consumed by the comparison,
specialized to the untwisted character and the required interval exponent. -/
abbrev ConductorOneWindowScale : Prop :=
  ChebyshevInequalityAtWindowScale (Fam := FamP)
    (fun Fm => Fm.toFamCore) (fun Fm => ChainTied Fm) (3/2) (Level.cyc PChar.one)

theorem conductorOneWindowScale_of_top (top : TopG)
    (host : HostExW (3/2) (GChi PChar.one).req) : ConductorOneWindowScale := by
  obtain ⟨eD, eL, e₀, hpos, hfam⟩ :=
    top (3/2) (GChi PChar.one) (by norm_num) host (hypV_of_cls PChar.one (3/2))
  refine ⟨eD, eL, e₀, hpos, fun e he hsmall => ?_⟩
  obtain ⟨Fm, hcls, htied⟩ := hfam e he hsmall
  exact ⟨Fm, eFamC_of_cls PChar.one _ Fm hcls, hcls.1, htied⟩

theorem sparsePrimeWindows_of_windowScale (supply : ConductorOneWindowScale) :
    Weil.SparsePrimeWindows := by
  obtain ⟨eD, eL, e₀, hpos, hfam⟩ := supply
  apply Weil.sparse_of_conductorOne_family_windows (d := eD + eL + 7) hpos
  intro e he hsmall
  obtain ⟨Fm, heFam, hwin, htied⟩ := hfam e he hsmall
  exact ⟨Fm.toFamCore.Win, (windows_iff _ _).mp hwin,
    UpperTheory.Comparison₂.level_gm_le_on_family_scales
      (Level.cyc PChar.one) eD eL e he Fm heFam htied⟩

theorem sparsePrimeWindows_of_original_family (top : TopG)
    (host : HostExW (3/2) (GChi PChar.one).req) : Weil.SparsePrimeWindows := by
  exact sparsePrimeWindows_of_windowScale (conductorOneWindowScale_of_top top host)

end HilbertPolya.Original

#print HilbertPolya.Original.ConductorOneWindowScale
#print HilbertPolya.Original.conductorOneWindowScale_of_top
#print axioms HilbertPolya.Original.conductorOneWindowScale_of_top
#print HilbertPolya.Original.sparsePrimeWindows_of_windowScale
#print axioms HilbertPolya.Original.sparsePrimeWindows_of_windowScale
#print HilbertPolya.Original.sparsePrimeWindows_of_original_family
#print axioms HilbertPolya.Original.sparsePrimeWindows_of_original_family
