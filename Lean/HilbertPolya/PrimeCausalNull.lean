import HilbertPolya.CausalCorrection
import HilbertPolya.VerticalInversion
import HilbertPolya.WeilPairing

noncomputable section
open Complex Filter MeasureTheory Set
namespace HilbertPolya.Weil.CutoffEstimate

private def K : Signal := fun t => (theta t : ℂ)
private def oddK (t : ℝ) : ℝ := -t * theta t
private def V : Signal := fun t => (oddK t : ℂ)
private def C (f : tests) : Signal := fun t => ((correlation f.val f.val t).re : ℂ)

private theorem oddK_decay (c : ℝ) : ∃ A ≥ (0:ℝ), ∀ t : ℝ, |oddK t| ≤ A * Real.exp (-(c*|t|)) := by
  obtain ⟨A,hA,h⟩ := theta_exp_bound (c+1)
  refine ⟨A,hA,fun t => ?_⟩
  rw [oddK, abs_mul, abs_neg]
  have ht : |t| ≤ Real.exp |t| := by linarith [Real.add_one_le_exp |t|]
  calc
    _ ≤ Real.exp |t| * (A * Real.exp (-((c+1)*|t|))) :=
      mul_le_mul ht (h t) (abs_nonneg _) (Real.exp_pos _).le
    _ = A * Real.exp (-((c+1)*|t|) + |t|) := by rw [Real.exp_add]; ring
    _ = _ := by congr 2; ring

private theorem weighted_bounded (g : ℝ → ℝ)
    (hg : ∀ c : ℝ, ∃ A ≥ (0:ℝ), ∀ t : ℝ, |g t| ≤ A*Real.exp (-(c*|t|))) (z : ℂ) :
    BddAbove (range fun t => ‖weighted g z t‖) := by
  obtain ⟨A,hA,h⟩ := hg ‖z‖
  refine ⟨A,?_⟩
  rintro _ ⟨t,rfl⟩
  change ‖weighted g z t‖ ≤ A
  rw [weighted, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  calc
    _ ≤ (A*Real.exp (-(‖z‖*|t|))) * Real.exp (‖z‖*|t|) :=
      mul_le_mul (h t) (weight_norm_le z t) (norm_nonneg _) (mul_nonneg hA (Real.exp_pos _).le)
    _ = A := by rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]

private theorem laplace_V (z : ℂ) : laplace V z = deriv thetaTransform z := by
  rw [deriv_thetaTransform]
  congr 1
  funext t
  simp [V, oddK]

private theorem causal_time_identity (f : tests) (hθ : thetaTransform = centeredXi) (a : Signal)
    (hi : ∀ z : ℂ, 1 < z.re → Integrable (damp a z))
    (ha : ∀ z : ℂ, 1 < z.re → centeredXi z * laplace a z = multiplier f.val z * deriv centeredXi z) :
    signalConv a K = signalConv (C f) V := by
  have hkc : Continuous theta := continuous_theta
  have hoc : Continuous oddK := continuous_id.neg.mul hkc
  have hK (z : ℂ) : Integrable (damp K z) := integrable_weighted measurable_theta theta_exp_bound z
  have hV (z : ℂ) : Integrable (damp V z) := integrable_weighted hoc.measurable oddK_decay z
  have hC (z : ℂ) : Integrable (damp (C f) z) := integrable_real_autocorrelation_laplace f z
  have hVcon (z : ℂ) : Continuous (damp V z) :=
    (Complex.continuous_ofReal.comp hoc).mul (by fun_prop)
  have hKcon (z : ℂ) : Continuous (damp K z) :=
    (Complex.continuous_ofReal.comp hkc).mul (by fun_prop)
  apply eq_of_laplace_line _ _ (2 : ℝ)
  · exact continuous_damped_convolution _ _ _ (hi _ (by norm_num)) (hKcon _)
      (weighted_bounded theta theta_exp_bound _)
  · exact continuous_damped_convolution _ _ _ (hC _) (hVcon _)
      (weighted_bounded oddK oddK_decay _)
  · intro z hz
    exact (laplace_convolution _ _ _ (hi z (by linarith)) (hK z)).1
  · intro z _
    exact (laplace_convolution _ _ _ (hC z) (hV z)).1
  · intro z hz
    rw [(laplace_convolution _ _ _ (hi z (by linarith)) (hK z)).2,
      (laplace_convolution _ _ _ (hC z) (hV z)).2, laplace_V,
      show laplace K z = thetaTransform z from rfl, hθ,
      show laplace (C f) z = multiplier f.val z from laplace_real_autocorrelation f z,
      mul_comm (laplace a z)]
    exact ha z (by linarith)

private theorem integrable_causal_piece (a : Signal) (hi : Integrable (damp a 2)) (t : ℝ) :
    Integrable (fun u : ℝ => a u * K (t-u)) := by
  obtain ⟨A,hA,h⟩ := theta_exp_bound 2
  let q := fun u : ℝ => K (t-u) * exp (2*(u:ℂ))
  have hc : Continuous q := (Complex.continuous_ofReal.comp
    (continuous_theta.comp (continuous_const.sub continuous_id))).mul (by fun_prop)
  have hq (u : ℝ) : ‖q u‖ ≤ A * Real.exp (2 * |t|) := by
    have ht : |u| ≤ |t| + |t-u| := by simpa only [sub_sub_cancel] using abs_sub t (t-u)
    simp only [q, K, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, Complex.re_ofNat]
    calc
      _ ≤ (A * Real.exp (-(2*|t-u|))) * Real.exp (2*u) :=
        mul_le_mul_of_nonneg_right (h _) (Real.exp_pos _).le
      _ ≤ _ := by
        rw [mul_assoc, ← Real.exp_add]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [le_abs_self u])) hA
  apply (hi.mul_bdd hc.aestronglyMeasurable (ae_of_all _ hq)).congr
  filter_upwards with u
  change a u * exp (-(2:ℂ)*u) * (K (t-u) * exp (2*(u:ℂ))) = _
  have he : exp (-(2:ℂ)*u) * exp (2*(u:ℂ)) = 1 := by
    rw [← Complex.exp_add, show -(2:ℂ)*u+2*u = 0 by ring, Complex.exp_zero]
  linear_combination a u * K (t-u) * he

private theorem odd_rhs (f : tests) (t : ℝ) : signalConv (C f) V (-t) = -signalConv (C f) V t := by
  change (∫ u : ℝ, C f u * V (-t-u)) = -(∫ u : ℝ, C f u * V (t-u))
  rw [← integral_neg_eq_self (fun u : ℝ => C f u * V (-t-u)) (μ := volume), ← integral_neg]
  apply integral_congr_ae
  filter_upwards with u
  change ((correlation f.val f.val (-u)).re : ℂ) * (oddK (-t - -u) : ℝ) = _
  rw [real_autocorrelation_even, show -t - -u = -(t-u) by ring]
  have hodd (s : ℝ) : oddK (-s) = -oddK s := by unfold oddK; rw [theta_even]; ring
  rw [hodd]
  simp [C, V]

/-- Inversion of the damped one-sided causal transform gives the null
identity on the whole real line. The evenized test is retained before
reflection, so the proof applies to arbitrary finite complex combinations. -/
theorem theta_null_of_one_sided_transform (f : tests) (hθ : thetaTransform = centeredXi) (a : Signal)
    (hi : ∀ z : ℂ, 1 < z.re → Integrable (damp a z))
    (ha : ∀ z : ℂ, 1 < z.re → centeredXi z * laplace a z = multiplier f.val z * deriv centeredXi z)
    (hs : ∀ u : ℝ, (primeCorrelation f u : ℂ) = a u + a (-u)) (t : ℝ) :
    (∫ u : ℝ, theta (t-u) * primeCorrelation f u) = 0 := by
  have htime := causal_time_identity f hθ a hi ha
  have hpiece := integrable_causal_piece a (hi 2 (by norm_num))
  have ref (u : ℝ) : K (t-u) = K (-t - -u) := by
    unfold K
    rw [show -t - -u = -(t-u) by ring, theta_even]
  have hneg : Integrable (fun u : ℝ => a (-u) * K (t-u)) := by
    exact (hpiece (-t)).comp_neg.congr (ae_of_all _ fun u => by
      change a (-u) * K (-t - -u) = a (-u)*K (t-u)
      rw [ref u])
  have he : (∫ u : ℝ, a (-u) * K (t-u)) = signalConv a K (-t) := by
    simp_rw [ref]
    exact integral_neg_eq_self (fun u : ℝ => a u * K (-t-u)) volume
  apply Complex.ofReal_injective
  have hc : ((∫ u : ℝ, theta (t-u) * primeCorrelation f u : ℝ) : ℂ) =
      ∫ u : ℝ, ((theta (t-u) * primeCorrelation f u : ℝ) : ℂ) :=
    integral_complex_ofReal.symm
  rw [hc]
  calc
    _ = ∫ u : ℝ, a u*K (t-u) + a (-u)*K (t-u) := by
      apply integral_congr_ae
      filter_upwards with u
      rw [Complex.ofReal_mul, hs]
      unfold K
      ring
    _ = signalConv a K t + signalConv a K (-t) := by rw [integral_add (hpiece t) hneg, he]; rfl
    _ = 0 := by rw [htime, odd_rhs]; ring
    _ = _ := by simp

/-- A single one-sided density supplies the reflection, a common entire
correction, and both crossings. The cutoff sequence is needed only for the
local prime-correlation estimate. -/
theorem signedWindowData_of_one_sided_density (f : tests) (hθ : thetaTransform = centeredXi)
    (a : Signal) (hc : HasCompactSupport (positivePart f - a))
    (hi : ∀ z : ℂ, 1 < z.re → Integrable (damp a z))
    (ha : ∀ z : ℂ, 1 < z.re → centeredXi z * laplace a z = multiplier f.val z * deriv centeredXi z)
    (hs : ∀ u : ℝ, (primeCorrelation f u : ℂ) = a u + a (-u))
    (hw : ∀ ε : ℝ, 0 < ε → ∃ (P : ℝ) (U : ℕ → ℝ), (∀ n, 0 ≤ U n) ∧ Tendsto U atTop atTop ∧
      ∀ n, ∀ u ∈ Icc (120/121*U n) (122/121*U n), |primeCorrelation f u| ≤ P * Real.exp (ε*u)) :
    Nonempty (SignedWindowData f) := by
  have href := reflected_of_theta_null f (fun t _ => theta_null_of_one_sided_transform f hθ a hi ha hs t)
  obtain ⟨E₀,hE,hval⟩ := correction_of_causal_transform f href hθ a hc hi ha
  exact ⟨⟨E₀,hE,href,signed_crossings_of_transforms f href hθ hval,hw⟩⟩

end HilbertPolya.Weil.CutoffEstimate
