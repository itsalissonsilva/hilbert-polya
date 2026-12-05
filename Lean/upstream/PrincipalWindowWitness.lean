import PrincipalSupply
import HilbertPolya.PrimeWindow

namespace HilbertPolya.Weil

/-- The constant-one window from the tagged principal-character specialization. -/
theorem sparsePrimeWindows_of_principal_windows : SparsePrimeWindows := by
  intro η hη Y
  simpa only [ramp, AlpogeSimplified.ZetaEngine.Gz] using
    PrincipalSupply.principal_windows (1 / 2 + η) (by linarith) (max Y 1)

end HilbertPolya.Weil

#print PrincipalSupply.principal_windows
#print axioms PrincipalSupply.principal_windows
#print HilbertPolya.Weil.sparsePrimeWindows_of_principal_windows
#print axioms HilbertPolya.Weil.sparsePrimeWindows_of_principal_windows
