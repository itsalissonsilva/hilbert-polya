import PrincipalWindowWitness
import HilbertPolya.PrimeDilationFromWindows
import ProofDependencyAudit

noncomputable section
open Complex Set
namespace HilbertPolya.Weil

theorem prime_side_dilation :
    ∃ (laws : FormLaws) (positive : Positive),
      letI : FormLaws := laws
      letI : Fact Positive := ⟨positive⟩
      IsSelfAdjoint generator ∧
        {s : ℂ | IsNontrivialZetaZero s} =
          (fun z : ℂ => 1/2 + I*z) '' partialSpectrum generator ∧
        ∃ e : Space ≃ₗᵢ[ℂ] HilbertSeq lineOrdinates,
          (∀ (f : TestVector) (γ : lineOrdinates),
            e (FormCompletion.embed f) γ = sample (asTest f) γ) ∧
          (∀ x y : Space, (x,y) ∈ generator.graph ↔
            ∀ γ : lineOrdinates, e y γ = (γ.val : ℂ) * e x γ) := by
  let hw := sparsePrimeWindows_of_principal_windows
  let transfer := windowTransfer_of_primeCutoff (primeCutoffTransfer_of_sparsePrimeWindows hw)
  exact ⟨formLaws_of_archIntegrable (archIntegrable_of_windowTransfer transfer mixedWeil_explicitFormula),
    positive_of_windowTransfer transfer mixedWeil_explicitFormula,
    prime_dilation_of_sparsePrimeWindows hw⟩

end HilbertPolya.Weil

#print HilbertPolya.Weil.prime_side_dilation
#print axioms HilbertPolya.Weil.prime_side_dilation

-- The legacy-module header loads private theorem bodies. Audit the original
-- window root in this environment, independently of the local operator proof.
run_cmd do
  let source := System.FilePath.mk (← Lean.getFileName)
  let result ← ProofDependencyAudit.auditRoots (← Lean.getEnv)
    (source.withFileName "principal-zero-exclusion-names.txt") [`PrincipalSupply.principal_windows]
  if result != 0 then throwError "PrincipalSupply proof dependency audit returned {result}"
