import HilbertPolya.GammaHalf
import HilbertPolya.Parseval
import HilbertPolya.PrimeContinuity
import HilbertPolya.WeilStripDecay

noncomputable section
open Complex MeasureTheory Filter Set
open scoped FourierTransform ComplexConjugate
namespace HilbertPolya.Weil.CutoffEstimate

abbrev GammaHarmonicLimit : Prop := ∀ s : ℂ, 0 < s.re →
  Tendsto (fun N : ℕ => (Real.log N : ℝ) - ∑ n ∈ Finset.range (N+1), 1/(s+(n:ℂ)))
    atTop (nhds (digamma s))

private theorem psi_conj (hψ : GammaHarmonicLimit) {s : ℂ} (hs : 0 < s.re) :
    digamma (conj s) = conj (digamma s) := by
  have h := (Complex.continuous_conj.tendsto _).comp (hψ s hs)
  apply tendsto_nhds_unique (hψ (conj s) (by simpa using hs))
  simpa only [Function.comp_def,map_sub,map_sum,map_div₀,map_add,map_one,map_natCast,Complex.conj_ofReal] using h

private theorem arch_even (hψ : GammaHarmonicLimit) (r : ℝ) : archWeight (-r) = archWeight r := by
  let s : ℂ := 1/4+I*(r:ℂ)/2
  have hr : 0 < s.re := by simp [s]
  have he : (1/4+I*((-r : ℝ):ℂ)/2) = conj s := by
    simp only [s,map_add,map_mul,map_div₀,map_one,map_ofNat,Complex.conj_I,Complex.conj_ofReal,Complex.ofReal_neg]
    ring
  simp only [archWeight,he,psi_conj hψ hr,Complex.conj_re]
  rfl

private theorem gamma_symbol (hψ : GammaHarmonicLimit) (r : ℝ) :
    ((digamma (1/4+axisPoint r/2)-(Real.log Real.pi:ℝ))/2 +
     (digamma (1/4+(-axisPoint r)/2)-(Real.log Real.pi:ℝ))/2) = (archWeight r:ℂ) := by
  let s : ℂ := 1/4+I*(r:ℂ)/2
  have hr : 0 < s.re := by simp [s]
  have h₁ : 1/4+axisPoint r/2 = s := by unfold s axisPoint; ring
  have h₂ : 1/4+(-axisPoint r)/2 = conj s := by
    simp only [s,axisPoint,map_add,map_mul,map_div₀,map_one,map_ofNat,Complex.conj_I,Complex.conj_ofReal]
    ring
  rw [h₁,h₂,psi_conj hψ hr]
  have hadd := Complex.add_conj (digamma s)
  push_cast at hadd
  change _ = (((digamma s).re - Real.log Real.pi : ℝ) : ℂ)
  push_cast
  linear_combination hadd / 2

def gammaTrace (f : tests) (t : ℝ) : ℂ := gammaHalf f t + gammaHalf f (-t)

private theorem damp_reflect (a : Signal) (z : ℂ) (t : ℝ) :
    damp (fun u => a (-u)) z t = damp a (-z) (-t) := by simp [damp]

/-- Reflection gives exactly the actual real digamma weight on the entire
Fourier axis. Both terms carry the same evenized mixed multiplier. -/
theorem gammaTrace_laplace (hψ : GammaHarmonicLimit) (f : tests) (r : ℝ) :
    Integrable (damp (gammaTrace f) (axisPoint r)) ∧
    laplace (gammaTrace f) (axisPoint r) = (archWeight r : ℂ) * multiplier f.val (axisPoint r) := by
  let z := axisPoint r
  have hz : z.re = 0 := by simp [z,axisPoint]
  have hp := gammaHalf_transform hψ f (z := z) (by rw [hz])
  have hm := gammaHalf_transform hψ f (z := -z) (by simp [hz])
  have hneg : Integrable (damp (fun u => gammaHalf f (-u)) z) := by
    simpa only [funext (damp_reflect (gammaHalf f) z)] using hm.1.comp_neg
  have hR : laplace (fun u => gammaHalf f (-u)) z = laplace (gammaHalf f) (-z) := by
    change (∫ u, damp (fun u => gammaHalf f (-u)) z u) = ∫ u, damp (gammaHalf f) (-z) u
    simp only [damp_reflect]
    exact integral_neg_eq_self _ volume
  have hadd (t : ℝ) : damp (gammaTrace f) z t =
      damp (gammaHalf f) z t + damp (fun u => gammaHalf f (-u)) z t := by simp [damp,gammaTrace,add_mul]
  constructor
  · exact (hp.1.add hneg).congr (ae_of_all _ (fun t => (hadd t).symm))
  · change (∫ u, damp (gammaTrace f) z u) = _
    simp_rw [hadd]
    rw [integral_add hp.1 hneg]
    change laplace (gammaHalf f) z + laplace (fun u => gammaHalf f (-u)) z = _
    rw [hR,hp.2,hm.2,multiplier_neg,← add_mul,gamma_symbol hψ]

private theorem axis_fourier (f : Signal) (r : ℝ) : laplace f (axisPoint r) = fourier f r := by
  apply integral_congr_ae
  filter_upwards with u
  unfold axisPoint
  congr 2
  ring

private theorem angular_symbol (hψ : GammaHarmonicLimit) (f : tests) (r : ℝ) :
    (archWeight r : ℂ) * multiplier f.val (axisPoint r) =
      (Real.pi : ℂ) * (archTerm f f r + archTerm f f (-r)) := by
  have hs : star (axisPoint r) = -axisPoint r := by simp [axisPoint,mul_comm]
  simp only [multiplier,hs,neg_neg,←axisPoint_neg,axis_fourier,archTerm,arch_even hψ]
  field_simp [Real.pi_ne_zero]

theorem gammaTrace_fourier (hψ : GammaHarmonicLimit) (f : tests) (v : ℝ) :
    𝓕 (gammaTrace f) v = (Real.pi : ℂ) * (archTerm f f (2*Real.pi*v) + archTerm f f (-(2*Real.pi*v))) := by
  have hz : damp (gammaTrace f) 0 = gammaTrace f := by funext t; simp [damp]
  rw [← hz,show (0 : ℂ) = ((0 : ℝ):ℂ) by simp,vertical_fourier]
  simp only [Complex.ofReal_zero,zero_add]
  change laplace (gammaTrace f) (axisPoint (2*Real.pi*v)) = _
  rw [(gammaTrace_laplace hψ f (2*Real.pi*v)).2,angular_symbol hψ]

private theorem axis_weight_bound (hψ : GammaHarmonicLimit) :
    ∃ P ≥ (0:ℝ), ∀ r : ℝ, |archWeight r| ≤ P*(1+|r|) := by
  let M := ∫ u : ℝ, GammaResolvent.kernel u
  have hM : 0 ≤ M := integral_nonneg GammaResolvent.kernel_nonneg
  have hq (r : ℝ) : ‖laplace (fun u : ℝ => (GammaResolvent.kernel u:ℂ)) (axisPoint r)‖ ≤ M := by
    apply (norm_integral_le_integral_norm _).trans_eq
    apply integral_congr_ae
    filter_upwards with u
    simp [Complex.norm_exp,axisPoint,Complex.mul_re,Complex.mul_im,GammaResolvent.kernel_nonneg]
  let G := ‖digamma (1/4)‖ + |Real.log Real.pi|
  have hG : 0 ≤ G := add_nonneg (norm_nonneg _) (abs_nonneg _)
  refine ⟨G+2*M,by positivity,fun r => ?_⟩
  have hz : 0 ≤ (axisPoint r).re := by simp [axisPoint]
  have h := GammaResolvent.digamma_transform hψ hz
  let s : ℂ := 1/4+axisPoint r/2
  have he : digamma s = digamma (1/4)+2*(axisPoint r*laplace (fun u : ℝ => (GammaResolvent.kernel u:ℂ)) (axisPoint r)) := by
    unfold s; linear_combination 2*h
  have hd : ‖digamma s‖ ≤ ‖digamma (1/4)‖+2*(|r| * M) := by
    rw [he]
    apply (norm_add_le _ _).trans
    simp only [norm_mul,Complex.norm_ofNat,axisPoint,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]
    gcongr
    exact hq r
  change |(digamma (1/4+I*(r:ℂ)/2)).re - Real.log Real.pi| ≤ _
  rw [show 1/4+I*(r:ℂ)/2 = s by unfold s axisPoint; ring]
  have hr := Complex.abs_re_le_norm (digamma s)
  calc
    _ ≤ |(digamma s).re|+|Real.log Real.pi| := abs_sub _ _
    _ ≤ G+2*(|r| * M) := by unfold G; linarith
    _ ≤ _ := by nlinarith [mul_nonneg hG (abs_nonneg r)]

/-- Absolute archimedean integrability follows from the causal gamma
kernel and compact test regularity, before positivity is used. -/
theorem integrable_arch_diagonal_of_gamma (hψ : GammaHarmonicLimit) (f : tests) : Integrable (archTerm f f) := by
  obtain ⟨P,hP,hW⟩ := axis_weight_bound hψ
  have hr (n : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, |r|^n * ‖fourier f.val r‖ ≤ C := by
    obtain ⟨C,hC,h⟩ := laplace_strip_rapid 0 n f
    refine ⟨C,hC,fun r => ?_⟩
    have hh := h (axisPoint r) (by simp [axisPoint])
    rw [axis_fourier] at hh
    simpa [axisPoint,norm_mul] using hh
  obtain ⟨C₀,h₀,e₀⟩ := hr 0
  obtain ⟨C₁,h₁,e₁⟩ := hr 1
  obtain ⟨C₂,h₂,e₂⟩ := hr 2
  obtain ⟨C₃,h₃,e₃⟩ := hr 3
  simp only [pow_zero,one_mul] at e₀
  let D := P*C₀ * (C₀+C₁+C₂+C₃)
  have hm : Measurable (archTerm f f) := by
    have hF : Continuous (fourier f.val) := by
      have hL := (differentiable_laplace_compact (test_regular f).2).continuous
      have ha : Continuous axisPoint := by unfold axisPoint; fun_prop
      simpa only [Function.comp_def,axis_fourier] using hL.comp ha
    have hw : Measurable archWeight := (Complex.measurable_re.comp
      (meromorphic_digamma.measurable.comp (show Measurable (fun r : ℝ => 1/4+I*(r:ℂ)/2) by fun_prop))).sub measurable_const
    unfold archTerm
    exact (((Complex.measurable_ofReal.comp hw).mul hF.measurable).mul hF.star.measurable).div_const _
  apply (integrable_inv_one_add_sq.const_mul D).mono' hm.aestronglyMeasurable
  filter_upwards with r
  have ha : (1+|r|)*(1+r^2)*‖fourier f.val r‖ ≤ C₀+C₁+C₂+C₃ := by
    rw [←sq_abs r]
    nlinarith [e₀ r,e₁ r,e₂ r,e₃ r]
  rw [show D*(1+r^2)⁻¹ = D/(1+r^2) by ring,le_div_iff₀ (by positivity)]
  have hF := norm_nonneg (fourier f.val r)
  have hnorm : ‖archTerm f f r‖ ≤ P*(1+|r|)*‖fourier f.val r‖*C₀ := by
    unfold archTerm
    rw [norm_div,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,norm_star]
    apply le_trans (div_le_self (by positivity) (by norm_num [norm_mul]; linarith [Real.pi_gt_three]))
    gcongr
    · exact hW r
    · exact e₀ r
  calc
    _ ≤ (P*(1+|r|)*‖fourier f.val r‖*C₀)*(1+r^2) := mul_le_mul_of_nonneg_right hnorm (by positivity)
    _ = (P*C₀)*((1+|r|)*(1+r^2)*‖fourier f.val r‖) := by ring
    _ ≤ D := mul_le_mul_of_nonneg_left ha (mul_nonneg hP h₀)

/-- Pointwise Fourier inversion with the change from cycles to angular
frequency recovers the original translated archimedean integral, including
all mixed coefficients and its real part. -/
theorem gammaHalf_reflection (hψ : GammaHarmonicLimit) (f : tests) (t : ℝ) :
    (((∫ ξ, archTerm (translateTest t f) f ξ).re : ℝ) : ℂ) = gammaHalf f t + gammaHalf f (-t) := by
  let A := archTerm f f
  let e := fun r : ℝ => exp (I*(r:ℂ)*t)
  let p := fun r : ℝ => e r*A r
  let b := fun r : ℝ => e r*(A r + A (-r))
  have hA : Integrable A := integrable_arch_diagonal_of_gamma hψ f
  have he : Continuous e := by dsimp [e]; fun_prop
  have heN (r : ℝ) : ‖e r‖ = 1 := by simp [e,Complex.norm_exp,Complex.mul_re,Complex.mul_im]
  have mul_e (g : Signal) (h : Integrable g) : Integrable (fun r => e r*g r) := by
    apply h.norm.mono' (he.aestronglyMeasurable.mul h.aestronglyMeasurable)
    exact ae_of_all _ fun r => by change ‖e r * g r‖ ≤ ‖g r‖; rw [norm_mul,heN,one_mul]
  have heStar (r : ℝ) : conj (e (-r)) = e r := by
    simp [e,←Complex.exp_conj]
  have hAr (r : ℝ) : conj (A r) = A r := archSwap f f r
  have hB : (∫ r, b r) = (∫ r, p r) + conj (∫ r, p r) := by
    change (∫ r : ℝ, e r * (A r + A (-r))) = _
    simp_rw [mul_add]
    rw [integral_add (mul_e A hA) (mul_e (fun r => A (-r)) hA.comp_neg)]
    congr 1
    have hneg (r : ℝ) : e r*A (-r) = conj (p (-r)) := by simp [p,heStar,hAr]
    simp_rw [hneg]
    rw [integral_neg_eq_self (fun r : ℝ => conj (p r)) volume,integral_conj]
  have hraw : (∫ r, p r) = ∫ r, archTerm (translateTest t f) f r := by
    apply integral_congr_ae
    filter_upwards with r
    rw [arch_shift_phase]
    simp [p,A,e,Complex.star_def,←Complex.exp_conj,mul_comm]
  have hc : Continuous (gammaTrace f) :=
    (continuous_gammaHalf f).add ((continuous_gammaHalf f).comp continuous_neg)
  have hi : Integrable (gammaTrace f) := by
    have hid : damp (gammaTrace f) (axisPoint 0) = gammaTrace f := by funext u; simp [damp,axisPoint]
    rw [← hid]
    exact (gammaTrace_laplace hψ f 0).1
  have hf : Integrable (𝓕 (gammaTrace f)) := by
    have h := (((hA.add hA.comp_neg).const_mul (Real.pi:ℂ)).comp_mul_left' (R := 2*Real.pi)
      (by positivity : (2:ℝ)*Real.pi ≠ 0))
    exact h.congr (ae_of_all _ (fun v => (gammaTrace_fourier hψ f v).symm))
  have inv := congrFun (hc.fourierInv_fourier_eq hi hf) t
  have hsc : (∫ v : ℝ, (Real.pi:ℂ)*b ((2*Real.pi)*v)) =
      (Real.pi:ℂ)*(2*(Real.pi:ℂ))⁻¹*(∫ v, b v) := by
    rw [integral_const_mul,Measure.integral_comp_mul_left,abs_of_pos (inv_pos.mpr (by positivity)),Complex.real_smul]
    push_cast
    ring
  change _ = gammaTrace f t
  rw [← inv,Real.fourierInv_eq']
  have hmain : (∫ v : ℝ, exp (↑(2*Real.pi*inner ℝ v t)*I) • 𝓕 (gammaTrace f) v) =
      ∫ v : ℝ, (Real.pi:ℂ)*b ((2*Real.pi)*v) := by
    apply integral_congr_ae
    filter_upwards with v
    rw [gammaTrace_fourier hψ f,smul_eq_mul]
    dsimp only [b,e,A]
    rw [show (↑(2*Real.pi*inner ℝ v t):ℂ)*I = I*(↑((2*Real.pi)*v):ℂ)*t by
      simp only [Real.inner_apply,Complex.ofReal_mul]; ring]
    ring
  rw [hmain,hsc,hB,Complex.add_conj,hraw]
  push_cast
  field_simp [Real.pi_ne_zero]
  <;> ring

end HilbertPolya.Weil.CutoffEstimate
