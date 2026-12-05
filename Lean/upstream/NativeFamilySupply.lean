import Development.AutomorphicArithmetic.ThetaCorrespondence.ThetaPairLifts.ThirdPlaceSeries.EveryCharacterOfLiteratureOfVWin
import Development.AutomorphicArithmetic.AutomorphicVarieties.ModularityArgument.ThresholdArguments.DenseThresholdCases.VwinOfRow
import Development.AutomorphicArithmetic.Foundations.LocalLanglands.LocalCentralUnits.RecTExists
import Development.AutomorphicArithmetic.Foundations.GaloisRepresentations.IntegralStructures.RowSrc
import NativeSparseFromSupply

/-! This separate target requires the large family-construction part of the original
Lean 4.33.1 environment. The proof follows its inputs down to the arithmetic
comparison. The native comparison and normalization have separate audit outputs. -/

namespace HilbertPolya.Original
open Formalism.HC UpperTheory.Top UpperTheory.LiteratureTheorems
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 4000000

theorem conductorOneWindowScale_from_original : ConductorOneWindowScale := by
  let row := UpperTheory.Gal.Int.galoisLocalGlobalStrong_recParameter
  let literature : OpenLiteratureStatements := ⟨row, UpperTheory.Zero.LLC.recTExists, row⟩
  let P := published_results_eigen literature
  let F := published_results_first literature
  have localIdentities := theta_integrals_agree_and_local_matching_of_literature literature
  have covol := SelfIntersectionVolumeEstimates.topCovolSlim2_use_alt_alt
    (resolution_char_zero_of_literature literature) (principalisation_char_zero_of_literature literature)
    (poincare_lelong_inv_of_literature literature) PositivityTheory.Pf1.HilbertSamuelMoriwaki.hsUse_outright
    PositivityTheory.Pf1.HilbertSamuelMoriwaki.moriwakiBig_outright (fargues_exact_of_literature literature)
    (zarhin_statement literature) (nef_rr_of_literature literature)
    (siegel_toroidal_integral_of_literature literature) (toroidal_for_fan_ks_of_literature literature)
    (semi_abelian_lie_seminegative_of_literature literature) (point_separation_pair_of_literature literature)
    (ar_degree_of_literature literature) (published_results_arithmetic literature)
    (grothendieck_deformation_of_literature literature)
  let recT := local_langlands_gl_recT_exists_of_literature literature
  obtain ⟨family⟩ := UpperTheory.Lit.nonempty_hyps_definite_side_of_closed_bound
    P F localIdentities.1 localIdentities.2 covol recT (fun dep =>
      UpperTheory.N.boundAtTwoThree_linked_of_recT P.nLink (GlobalTheory.Mem.Top.Bl.parametersOfDependence recT dep))
  have top : TopG := GlobalTheory.Fc.forall_goal_of_shape_of_hyps _ _ _ _
    (shape_closed_link_n_of_green (GlobalTheory.GreenBridge.green_of_regular P.greenRegularCharacters))
    trivial trivial family
  exact conductorOneWindowScale_of_top top (supplyChi PChar.one (UpperTheory.One.vwin_of_row row PChar.one))

theorem sparsePrimeWindows_from_original : Weil.SparsePrimeWindows := by
  exact sparsePrimeWindows_of_windowScale conductorOneWindowScale_from_original

end HilbertPolya.Original

#print HilbertPolya.Original.conductorOneWindowScale_from_original
#print axioms HilbertPolya.Original.conductorOneWindowScale_from_original
#print HilbertPolya.Original.sparsePrimeWindows_from_original
#print axioms HilbertPolya.Original.sparsePrimeWindows_from_original
