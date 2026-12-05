import HilbertPolya.WeilTransfer
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence

noncomputable section
open Complex Filter MeasureTheory Set
namespace HilbertPolya.Weil.GammaResolvent

def rate (n : ℕ) : ℝ := 2*n+1/2
private theorem rate_pos (n : ℕ) : 0 < rate n := by unfold rate; positivity

private def atom (n : ℕ) := (Ioi (0 : ℝ)).indicator (fun u : ℝ => Real.exp (-rate n*u)/rate n)

/-- The causal first antiderivative of the nonconstant part of the gamma weight. -/
def kernel (u : ℝ) : ℝ := ∑' n : ℕ, atom n u

private theorem atom_nonneg (n : ℕ) (u : ℝ) : 0 ≤ atom n u := by
  by_cases h : 0 < u
  · simpa [atom,h] using (div_nonneg (Real.exp_pos (-rate n*u)).le (rate_pos n).le)
  · simp [atom,h]

private theorem summable_mass : Summable (fun n : ℕ => 1/(rate n)^2) := by
  have h : Summable (fun n : ℕ => 1 / ((n : ℝ)+1)^2) := by
    simpa using (summable_nat_add_iff (f := fun n : ℕ => 1 / (n:ℝ)^2) 1).2
      (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2))
  apply Summable.of_nonneg_of_le (fun n => by positivity) ?_ (h.mul_left 4)
  intro n
  have hn := Nat.cast_nonneg (α := ℝ) n
  have ha := rate_pos n
  change 1/(rate n)^2 ≤ 4 * (1/((n:ℝ)+1)^2)
  rw [mul_one_div, div_le_div_iff₀ (sq_pos_of_pos ha) (sq_pos_of_pos (by linarith))]
  unfold rate
  nlinarith [sq_nonneg (n:ℝ)]

private theorem atom_L1 (n : ℕ) : Integrable (atom n) := by
  apply (integrable_indicator_iff measurableSet_Ioi).mpr
  exact (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (rate_pos n)) 0).div_const _

private theorem atom_mass (n : ℕ) : (∫ u, atom n u) = 1 / (rate n)^2 := by
  rw [atom, integral_indicator measurableSet_Ioi, integral_div,
    integral_exp_mul_Ioi (neg_lt_zero.mpr (rate_pos n))]
  simp [pow_two, div_eq_mul_inv]

theorem kernel_nonneg (u : ℝ) : 0 ≤ kernel u := tsum_nonneg fun n => atom_nonneg n u

theorem kernel_nonpos {u : ℝ} (hu : u ≤ 0) : kernel u = 0 := by
  simp [kernel, atom, not_lt.mpr hu]

/-- The total mass is a convergent positive inverse-square sum. -/
theorem kernel_mass : (∫ u : ℝ, kernel u) = ∑' n : ℕ, 1/(rate n)^2 := by
  have hN (n : ℕ) : (∫ u, ‖atom n u‖) = 1/(rate n)^2 := by
    simp_rw [Real.norm_eq_abs, abs_of_nonneg (atom_nonneg n _)]
    exact atom_mass n
  have hsum : Summable fun n : ℕ => ∫ u, ‖atom n u‖ := by simpa only [hN] using summable_mass
  change (∫ u : ℝ, ∑' n : ℕ, atom n u) = _
  rw [← integral_tsum_of_summable_integral_norm atom_L1 hsum]
  simp only [atom_mass]

theorem kernel_integrable : Integrable kernel := by
  by_contra hn
  have h := (integral_undef hn).symm.trans kernel_mass
  have hpos : 0 < ∑' n : ℕ, 1/(rate n)^2 :=
    lt_of_lt_of_le (by norm_num [rate] : 0 < 1/(rate 0)^2)
      (summable_mass.le_tsum 0 (fun n _ => by positivity))
  linarith

private def factor (z : ℂ) (n : ℕ) : ℂ := 1 / ((rate n : ℂ) * (rate n + z))
private def tilted (z : ℂ) (n : ℕ) (u : ℝ) : ℂ := (atom n u : ℂ) * exp (-z*u)

private theorem norm_tilted_le (z : ℂ) (hz : 0 ≤ z.re) (n : ℕ) (u : ℝ) :
    ‖tilted z n u‖ ≤ atom n u := by
  by_cases hu : 0 < u
  · rw [tilted, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (atom_nonneg n u)]
    apply mul_le_of_le_one_right (atom_nonneg n u)
    rw [Complex.norm_exp, Real.exp_le_one_iff, Complex.mul_re]
    simp only [Complex.neg_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hz) hu.le
  · simp [tilted, atom, hu]

private theorem tilted_integrable {z : ℂ} (hz : 0 ≤ z.re) (n : ℕ) : Integrable (tilted z n) := by
  apply (atom_L1 n).mono' ?_ (ae_of_all _ (norm_tilted_le z hz n))
  change AEStronglyMeasurable (fun u : ℝ => (atom n u : ℂ) * exp (-z*u)) volume
  have hE : Continuous (fun u : ℝ => exp (-z*u)) := by fun_prop
  exact (Complex.ofRealCLM.integrable_comp (μ := volume) (atom_L1 n)).aestronglyMeasurable.mul hE.aestronglyMeasurable

private theorem tilted_mass {z : ℂ} (hz : 0 ≤ z.re) (n : ℕ) :
    (∫ u, tilted z n u) = factor z n := by
  have he : tilted z n = (Ioi (0 : ℝ)).indicator (fun t : ℝ => exp (-((rate n:ℂ)+z)*t) / rate n) := by
    funext u
    by_cases hu : 0 < u
    · simp only [tilted, atom, Set.mem_Ioi, hu, Set.indicator_of_mem, Complex.ofReal_div,
        Complex.ofReal_exp, Complex.ofReal_mul, Complex.ofReal_neg, div_mul_eq_mul_div,
        ← Complex.exp_add]
      congr 2
      ring
    · simp [tilted, atom, hu]
  have hb : (-((rate n : ℂ)+z)).re < 0 := by simp; linarith [rate_pos n]
  rw [he, integral_indicator measurableSet_Ioi, integral_div, integral_exp_mul_complex_Ioi hb]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, neg_div_neg_eq, factor, div_div]
  rw [mul_comm]

/-- Absolute convergence holds even on the imaginary axis. -/
theorem transform {z : ℂ} (hz : 0 ≤ z.re) :
    Integrable (fun u : ℝ => (kernel u : ℂ)*exp (-z*u)) ∧
    laplace (fun u : ℝ => (kernel u : ℂ)) z = ∑' n : ℕ, factor z n := by
  have hterm (u : ℝ) : (kernel u : ℂ)*exp (-z*u) = ∑' n : ℕ, tilted z n u := by
    rw [kernel, Complex.ofReal_tsum, ← tsum_mul_right]; rfl
  have hsum : Summable (fun n : ℕ => ∫ u, ‖tilted z n u‖) := by
    apply Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) ?_ summable_mass
    intro n
    rw [← atom_mass]
    exact integral_mono (tilted_integrable hz n).norm (atom_L1 n) (norm_tilted_le _ hz n)
  constructor
  · apply kernel_integrable.mono' ?_ ?_
    · exact (Complex.ofRealCLM.integrable_comp (μ := volume) kernel_integrable).aestronglyMeasurable.mul (by fun_prop)
    · filter_upwards with u
      by_cases hu : 0 < u
      · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (kernel_nonneg _)]
        apply mul_le_of_le_one_right (kernel_nonneg _)
        rw [Complex.norm_exp, Real.exp_le_one_iff, Complex.mul_re]
        simp only [Complex.neg_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
        exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hz) hu.le
      · simp [kernel_nonpos (le_of_not_gt hu)]
  · unfold laplace
    simp_rw [hterm]
    rw [← integral_tsum_of_summable_integral_norm (tilted_integrable hz) hsum]
    simp_rw [tilted_mass hz]

/-- The standard Euler harmonic limit suffices to identify the causal
resolvent with the digamma symbol on the closed right half-plane. -/
theorem digamma_transform
    (hψ : ∀ s : ℂ, 0 < s.re →
      Tendsto (fun N : ℕ => (Real.log N : ℝ) - ∑ n ∈ Finset.range (N+1), 1/(s+(n:ℂ)))
        atTop (nhds (digamma s))) {z : ℂ} (hz : 0 ≤ z.re) :
    (digamma (1/4+z/2)-digamma (1/4))/2 = z * laplace (fun u : ℝ => (kernel u : ℂ)) z := by
  have hs : Summable (factor z) := by
    apply summable_mass.of_norm_bounded
    intro n
    have hb := rate_pos n
    have hre : rate n ≤ ‖(rate n : ℂ)+z‖ := by
      have hh := (le_abs_self _).trans (Complex.abs_re_le_norm ((rate n : ℂ)+z))
      simp only [Complex.add_re, Complex.ofReal_re] at hh
      linarith
    rw [factor,norm_div,norm_one,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hb,pow_two]
    exact one_div_le_one_div_of_le (mul_pos hb hb) (mul_le_mul_of_nonneg_left hre hb.le)
  have hid (n : ℕ) :
      (1 / ((1:ℂ)/4+n) - 1 / (1/4+z/2+n))/2 = z * factor z n := by
    have hn := Nat.cast_nonneg (α := ℝ) n
    have h1 : ((1:ℂ)/4+n) ≠ 0 := by
      intro h; have hr := congrArg Complex.re h; simp at hr; linarith
    have h2 : (1/4+z/2+(n:ℂ)) ≠ 0 := by
      intro h; have hr := congrArg Complex.re h; simp at hr; linarith
    have he : (rate n : ℂ) = 2*((1:ℂ)/4+n) := by simp [rate]; ring
    have he' : (rate n : ℂ)+z = 2*(1/4+z/2+n) := by rw [he]; ring
    rw [factor,he',he]
    have haux (x y : ℂ) (hx : x ≠ 0) (hy : y ≠ 0) :
        (1/x-1/y)/2 = (2*(y-x)) * (1/(2*x*(2*y))) := by field_simp
    have hdiff : 2*((1/4+z/2+(n:ℂ)) - (1/4+n)) = z := by ring
    exact (haux _ _ h1 h2).trans (by rw [hdiff])
  have hb : 0 < ((1:ℂ)/4+z/2).re := by simp; linarith
  have hD := ((hψ _ hb).sub (hψ (1/4) (by norm_num))).div_const 2
  have hS := (hs.mul_left z).hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  rw [(transform hz).2, ← tsum_mul_left]
  apply tendsto_nhds_unique _ hS
  apply hD.congr'
  filter_upwards with N
  change ((_ - ∑ n ∈ Finset.range (N+1), 1/(1/4+z/2+(n:ℂ))) -
    (_ - ∑ n ∈ Finset.range (N+1), 1/((1:ℂ)/4+n)))/2 = _
  rw [sub_sub_sub_cancel_left, ← Finset.sum_sub_distrib, Finset.sum_div]
  exact Finset.sum_congr rfl (fun n _ => hid n)

end HilbertPolya.Weil.GammaResolvent
