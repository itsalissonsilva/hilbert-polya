import HilbertPolya.GammaWindow

noncomputable section
open MeasureTheory Set
namespace HilbertPolya.Weil

def peakConstant : ℝ := 2*Stirling.stirlingSeq 1

theorem peakConstant_pos : 0 < peakConstant := by
  unfold peakConstant
  exact mul_pos (by norm_num) (Stirling.stirlingSeq'_pos 0)

private theorem factorial_peak {j : ℕ} (hj : 0 < j) :
    (j.factorial : ℝ) ≤ peakConstant * j * ((j : ℝ)/Real.exp 1)^j := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  have hl : Stirling.stirlingSeq (n+1) ≤ Stirling.stirlingSeq 1 :=
    Stirling.stirlingSeq'_antitone (Nat.zero_le n)
  have hp : (0 : ℝ) < (n+1 : ℕ) := by positivity
  have hden : (0 : ℝ) < Real.sqrt (2*((n+1 : ℕ):ℝ)) *
      (((n+1 : ℕ):ℝ)/Real.exp 1)^(n+1) := by positivity
  change _ / _ ≤ _ at hl
  have hh := (div_le_iff₀ hden).mp hl
  have hs : Real.sqrt (2*((n+1 : ℕ):ℝ)) ≤ 2*((n+1 : ℕ):ℝ) := by
    apply (Real.sqrt_le_iff).mpr
    constructor
    · positivity
    · push_cast
      nlinarith [Nat.cast_nonneg (α := ℝ) n, sq_nonneg (n:ℝ)]
  refine hh.trans ?_
  unfold peakConstant
  have hf : 0 ≤ Stirling.stirlingSeq 1 := (Stirling.stirlingSeq'_pos 0).le
  calc
    _ ≤ Stirling.stirlingSeq 1 * ((2*((n+1 : ℕ):ℝ)) * (((n+1 : ℕ):ℝ)/Real.exp 1)^(n+1)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hs (by positivity)) hf
    _ = _ := by simp only [Nat.succ_eq_add_one]; ring

private theorem shape_near_peak {j : ℕ} {x D : ℝ}
    (hj : 0 < (j : ℝ)) (hD : 0 ≤ D) (hleft : (j:ℝ)-D ≤ x) (hright : x ≤ (j:ℝ)+D)
    (hbig : 2*D ≤ (j:ℝ)) :
    ((j : ℝ)/Real.exp 1)^j ≤ Real.exp (3*D) * x^j * Real.exp (-x) := by
  have hx : 0 < x := by linarith
  have ratio : 0 < x/j := div_pos hx hj
  have hlog := Real.one_sub_inv_le_log_of_pos ratio
  rw [inv_div] at hlog
  have hxj : -2*D ≤ (j:ℝ)*(1-(j:ℝ)/x) := by
    apply (mul_le_mul_iff_of_pos_right hx).mp
    field_simp [hx.ne']
    nlinarith [mul_nonneg hj.le (sub_nonneg.mpr hleft),
      mul_nonneg hD (show 0 ≤ 2*x-j by linarith)]
  have hl : -2*D ≤ (j:ℝ) * Real.log (x/j) :=
    hxj.trans (mul_le_mul_of_nonneg_left hlog hj.le)
  rw [Real.log_div hx.ne' hj.ne'] at hl
  have hex (p : ℝ) (hp : 0 < p) : p^j = Real.exp ((j:ℝ)*Real.log p) := by
    rw [Real.exp_nat_mul, Real.exp_log hp]
  rw [hex _ (div_pos hj (Real.exp_pos 1)), hex x hx, Real.log_div hj.ne' (Real.exp_pos 1).ne',
    Real.log_exp, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  linarith

/-- A reciprocal lower bound of order T on any fixed-radius interval about
the gamma center. This polynomial loss suffices for arbitrarily small
exponential order. -/
theorem gammaWeight_lower_on_window {B T t : ℝ} (hB : 0 ≤ B)
    (hT : (2*(momentRate*B+1)+1)/momentRate ≤ T) (ht : t ∈ Icc (T-B) (T+B)) :
    1 ≤ (peakConstant * Real.exp (3*(momentRate*B+1))) * T * gammaWeight ⌊momentRate*T⌋₊ t := by
  let b := momentRate
  let j := ⌊momentRate*T⌋₊
  let D := b*B+1
  have hb : 0 < b := by norm_num [b, momentRate]
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hlarge : 2*D+1 ≤ b*T := by
    have := (div_le_iff₀ hb).mp hT
    linarith
  have hbj : b*T < (j:ℝ)+1 := Nat.lt_floor_add_one _
  have hjb : (j:ℝ) ≤ b*T := Nat.floor_le (by linarith)
  have hj : 0 < (j:ℝ) := by dsimp [D] at hlarge; nlinarith [mul_nonneg hb.le hB]
  have hshape := shape_near_peak (j := j) (x := b*t) (D := D) hj hD
    (by dsimp [D]; nlinarith [mul_le_mul_of_nonneg_left ht.1 hb.le])
    (by dsimp [D]; nlinarith [mul_le_mul_of_nonneg_left ht.2 hb.le]) (by linarith)
  have hfac := factorial_peak (j := j) (by exact_mod_cast hj)
  have he := hfac.trans (mul_le_mul_of_nonneg_left hshape (mul_nonneg peakConstant_pos.le hj.le))
  have htnon : 0 ≤ t := by
    have hpos := mul_le_mul_of_nonneg_left ht.1 hb.le
    dsimp [D] at hlarge
    nlinarith [mul_nonneg hb.le hB]
  have hn := he.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hjb peakConstant_pos.le)
    (show 0 ≤ Real.exp (3*D)*(b*t)^j*Real.exp (-(b*t)) by positivity))
  change 1 ≤ (peakConstant * Real.exp (3*D)) * T * (b^(j+1) / j.factorial * t^j * Real.exp (-b*t))
  have hjf : 0 < (j.factorial : ℝ) := by positivity
  apply (mul_le_mul_iff_of_pos_right hjf).mp
  calc
    1 * (j.factorial : ℝ) = (j.factorial : ℝ) := one_mul _
    _ ≤ _ := hn
    _ = _ := by rw [mul_pow, pow_succ, ← neg_mul]; field_simp

end HilbertPolya.Weil
