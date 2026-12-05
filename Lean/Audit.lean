import HilbertPolya

-- Run from the Lean directory with `lake env lean Audit.lean`.
#check @HilbertPolya.Weil.hilbertPolya_of_windowTransfer
#check @HilbertPolya.Weil.hilbertPolya_of_primeCutoff
#check HilbertPolya.Weil.prime_generator_of_positive
#check HilbertPolya.Weil.prime_dilation_spectral_theorem
#check HilbertPolya.Weil.prime_dilation_fourier_model
#check HilbertPolya.Weil.prime_dilation_of_signed_windows
#print axioms HilbertPolya.StrongGenerator.isSelfAdjoint
#print axioms HilbertPolya.Weil.form_translate
#print axioms HilbertPolya.Weil.positive_of_windowTransfer
#print axioms HilbertPolya.Weil.CutoffEstimate.converges
#print axioms HilbertPolya.Weil.normalizedRamp_global_bound
#print axioms HilbertPolya.Weil.hilbertPolya_of_windowTransfer
#print axioms HilbertPolya.Weil.hilbertPolya_of_primeCutoff
#print axioms HilbertPolya.Weil.prime_dilation_spectral_theorem
#print axioms HilbertPolya.Weil.prime_dilation_fourier_model
#print axioms HilbertPolya.Weil.prime_generator_of_positive
#print axioms HilbertPolya.Weil.prime_dilation_of_signed_windows
#print axioms HilbertPolya.Weil.PrimeJumps.normalizedRamp_weak
#print axioms HilbertPolya.Weil.real_autocorrelation_pole

-- The finite disk, true Euler transform, and mixed multiplier are checked
-- before any call to the conditional spectral theorem.
#check HilbertPolya.Weil.norm_completedZeta₀_le_real_moment
#check HilbertPolya.Weil.ramp_disk_zeta₁_ne_zero
#check HilbertPolya.Weil.rampTransform_eq_logDerivativeRamp
#check HilbertPolya.Weil.weil_circle_residues
#check HilbertPolya.Weil.multiplier_strip_rapid
#print axioms HilbertPolya.Weil.ramp_disk_zeta₁_ne_zero
#print axioms HilbertPolya.Weil.rampTransform_eq_logDerivativeRamp
#print axioms HilbertPolya.Weil.weil_circle_residues
#print axioms HilbertPolya.Weil.multiplier_strip_rapid
#check HilbertPolya.Weil.signedRampMoment_uniform_arithmetic
#print axioms HilbertPolya.Weil.signedRampMoment_uniform_arithmetic
#check HilbertPolya.Weil.thetaPrimitive_second
#check HilbertPolya.Weil.completedZeta₀_eq_thetaPrimitive
#print axioms HilbertPolya.Weil.completedZeta₀_eq_thetaPrimitive
#check HilbertPolya.Weil.weil_mixed_circle_residues
#print axioms HilbertPolya.Weil.weil_mixed_circle_residues
#check HilbertPolya.Weil.arithmetic_local_mass_windows
#print axioms HilbertPolya.Weil.arithmetic_local_mass_windows
#check HilbertPolya.Weil.CutoffEstimate.laplace_autocorrelation_primeJumpHalf
#print axioms HilbertPolya.Weil.CutoffEstimate.laplace_autocorrelation_primeJumpHalf
#check HilbertPolya.Weil.CutoffEstimate.signedWindowData_of_one_sided_density
#print axioms HilbertPolya.Weil.CutoffEstimate.signedWindowData_of_one_sided_density
#check HilbertPolya.Weil.xi_disk_count_quadratic
#check HilbertPolya.Weil.summable_weil_residue_norm
#check HilbertPolya.Weil.summable_weil_residue_re
#print axioms HilbertPolya.Weil.summable_weil_residue_norm
#check HilbertPolya.Weil.actual_primeCorrelation_windows
#print axioms HilbertPolya.Weil.actual_primeCorrelation_windows
#check HilbertPolya.Weil.thetaTransform_eq_centeredXi
#print axioms HilbertPolya.Weil.thetaTransform_eq_centeredXi
#check HilbertPolya.Weil.CutoffEstimate.causalPole_reflection
#check HilbertPolya.Weil.CutoffEstimate.causalPole_transform
#check HilbertPolya.Weil.CutoffEstimate.polePair_transform
#check HilbertPolya.Weil.xi_good_heights
#print axioms HilbertPolya.Weil.xi_good_heights
#check HilbertPolya.Weil.centeredXi_euler_derivative
#print axioms HilbertPolya.Weil.centeredXi_euler_derivative
#check HilbertPolya.Weil.CutoffEstimate.weil_prime_vertical_angular
#print axioms HilbertPolya.Weil.CutoffEstimate.weil_prime_vertical_angular
#check HilbertPolya.Weil.CutoffEstimate.gammaHalf_reflection
#print axioms HilbertPolya.Weil.CutoffEstimate.gammaHalf_reflection
#check HilbertPolya.Weil.primeCutoffTransfer_of_gamma_and_windows
#print axioms HilbertPolya.Weil.primeCutoffTransfer_of_gamma_and_windows
#print HilbertPolya.Weil.primeCutoffTransfer_of_sparsePrimeWindows
#print axioms HilbertPolya.Weil.primeCutoffTransfer_of_sparsePrimeWindows
#check HilbertPolya.Weil.xi_polar_parts_on_good_heights
#print axioms HilbertPolya.Weil.xi_polar_parts_on_good_heights
#check HilbertPolya.Weil.primeCutoffTransfer_of_windows_and_density
#print axioms HilbertPolya.Weil.primeCutoffTransfer_of_windows_and_density
#check HilbertPolya.Weil.xi_good_horizontal_sequence
#print axioms HilbertPolya.Weil.xi_good_horizontal_sequence
#check HilbertPolya.Weil.CutoffEstimate.centeredXi_euler_vertical_identity
#print axioms HilbertPolya.Weil.CutoffEstimate.centeredXi_euler_vertical_identity
#print HilbertPolya.Weil.mixedWeil_explicitFormula
#print axioms HilbertPolya.Weil.mixedWeil_explicitFormula
#check HilbertPolya.Weil.sample_norm_sq
#check HilbertPolya.diagonal_eigenvector_single
#print HilbertPolya.Weil.prime_dilation_spectral_theorem

-- Operator-first source. The positive-form theorem takes its cutoff
-- from the bounded unitary orbit, and matches each zero individually.
#check HilbertPolya.Weil.abs_re_form_translate_le_self
#check HilbertPolya.Weil.primeCorrelationWindows_of_bounded
#check HilbertPolya.Weil.primeCutoffTransfer_of_bounded_primeCorrelation
#check HilbertPolya.Weil.Sampling.fourier_model
#print HilbertPolya.Weil.generator_zero_locations
#print axioms HilbertPolya.Weil.primeCutoffTransfer_of_bounded_primeCorrelation
#print HilbertPolya.Weil.prime_dilation_of_positive
#print axioms HilbertPolya.Weil.prime_dilation_of_positive
#print HilbertPolya.Weil.prime_dilation_of_sparsePrimeWindows
#print axioms HilbertPolya.Weil.prime_dilation_of_sparsePrimeWindows
