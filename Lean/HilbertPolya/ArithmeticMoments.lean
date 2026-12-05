import HilbertPolya.RampEuler
import HilbertPolya.ThetaDisk

namespace HilbertPolya.Weil

/-- Uniform signed gamma moments of the actual floor-truncated prime ramp.
The low disk is supplied by the theta integral and the Euler half-plane. -/
theorem signedRampMoment_uniform_arithmetic :
    ∃ C : ℝ, ∀ j : ℕ, |signedRampMoment j| ≤ C :=
  signedRampMoment_uniform_of_low_rectangle theta_rectangle_zeta_ne_zero

end HilbertPolya.Weil
