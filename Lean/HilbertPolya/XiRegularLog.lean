import HilbertPolya.RegularLogDerivative
import HilbertPolya.WeilRealMoment
import HilbertPolya.ThetaDisk
import HilbertPolya.WeilResidues
import Mathlib.Order.Interval.Set.Infinite

noncomputable section
open Complex Metric Set
namespace HilbertPolya.Weil

/-- Translate the disk to the fixed regular point corresponding to `s = 1`. -/
def fixedCenterXi (z : ℂ) : ℂ := centeredXi (1/2+z)

theorem fixedCenterXi_zero : fixedCenterXi 0 = 1/2 := by norm_num [fixedCenterXi, centeredXi]

theorem differentiable_fixedCenterXi : Differentiable ℂ fixedCenterXi := by
  have hf : Differentiable ℂ (fun z : ℂ => 1/2+z) := by fun_prop
  exact differentiable_centeredXi.comp hf

/-- Select a radius in any nondegenerate positive interval. The finitely many
exceptional radii come from the actual zeros of the entire function. -/
theorem exists_fixedCenterXi_regular_radius {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    ∃ R ∈ Ioo a b, ∀ z ∈ sphere (0:ℂ) R, fixedCenterXi z ≠ 0 := by
  classical
  let F := (diskRoots (1/2) b).image (fun w : ℂ => ‖w-1/2‖)
  obtain ⟨R, hR, hF⟩ := (Set.Ioo_infinite hab).exists_notMem_finset F
  refine ⟨R,hR,?_⟩
  intro z hz he
  have hzR : ‖z‖ = R := by simpa [mem_sphere,dist_eq_norm] using hz
  have heq : (1/2+z:ℂ)-1/2 = z := by ring
  apply hF
  apply Finset.mem_image.mpr
  refine ⟨1/2+z,(mem_diskRoots _ _ _).mpr ⟨?_,he⟩,?_⟩
  · simpa [mem_closedBall,dist_eq_norm,heq,hzR] using hR.2.le
  · simp only [heq,hzR]

/-- A global upper bound for the modulus follows from the actual positive
theta Mellin moments. Its logarithm grows at most quadratically. -/
theorem fixedCenterXi_disk_upper (k : ℕ) {z : ℂ} (hz : ‖z‖ ≤ 2*(k:ℝ)) :
    ‖fixedCenterXi z‖ ≤ Real.exp (3+baselMajorant+(1+2*(k:ℝ))^2+(k:ℝ)^2) := by
  let s : ℂ := 1+z
  let a : ℝ := 2+2*(k:ℝ)
  let Y := (completedRiemannZeta₀ (a:ℂ)).re
  let D := (1+2*(k:ℝ))^2
  let E := Real.exp ((k:ℝ)^2)
  have hk := Nat.cast_nonneg (α := ℝ) k
  have hab : 1/2 < a := by dsimp [a]; linarith
  have hs1 : s-1 = z := by dsimp [s]; ring
  have hs : ‖s‖ ≤ 1+2*(k:ℝ) := by
    exact (norm_add_le 1 z).trans (by simpa using hz)
  have hre := abs_le.mp ((Complex.abs_re_le_norm z).trans hz)
  have hZ : ‖completedRiemannZeta₀ s‖ ≤ Y := norm_completedZeta₀_le_real_moment hab
    (by dsimp [a,s]; linarith [hre.1]) (by dsimp [a,s]; linarith [hre.2])
  have hfac : (k.factorial : ℝ) ≤ E := by
    calc
      _ ≤ (k:ℝ)^k := by exact_mod_cast Nat.factorial_le_pow k
      _ ≤ (Real.exp k)^k := pow_le_pow_left₀ hk
        (by linarith [Real.add_one_le_exp (k:ℝ)]) _
      _ = _ := by dsimp [E]; rw [← Real.exp_nat_mul]; congr 1; ring
  have hm := completedZeta₀_even_moment_bound k
  have ha : (a:ℂ) = 2+2*(k:ℂ) := by dsimp [a]; push_cast; ring
  have hY : Y ≤ 2+E*baselMajorant := by
    dsimp only [Y]; rw [ha]; exact hm.trans (by
      linarith [mul_le_mul_of_nonneg_right hfac baselMajorant_nonneg])
  have hD : 0 ≤ D := sq_nonneg _
  have hE : 1 ≤ E := Real.one_le_exp (sq_nonneg _)
  have hY' : Y ≤ (2+baselMajorant)*E := hY.trans (by nlinarith only [hE])
  have hprod : ‖s‖*‖s-1‖ ≤ D := by
    dsimp only [D]; rw [hs1,pow_two]
    exact mul_le_mul hs (by linarith) (norm_nonneg _) (by linarith)
  have hM : ‖fixedCenterXi z‖ ≤ 1+D*Y := by
    change ‖(1+(1/2+(1/2+z))*((1/2+(1/2+z))-1)*completedRiemannZeta₀ (1/2+(1/2+z)))/2‖ ≤ _
    rw [show (1/2+(1/2+z):ℂ) = s by dsimp [s]; ring,norm_div, Complex.norm_ofNat]
    have hp := mul_le_mul hprod hZ (norm_nonneg _) hD
    have hadd := norm_add_le (1:ℂ) (s*(s-1)*completedRiemannZeta₀ s)
    simp only [norm_one,norm_mul] at hadd
    linarith [mul_nonneg hD ((norm_nonneg _).trans hZ)]
  have hDex : D ≤ Real.exp D := by linarith [Real.add_one_le_exp D]
  have hDE : 1 ≤ Real.exp D * E := one_le_mul_of_one_le_of_one_le (Real.one_le_exp hD) hE
  have hbound := mul_le_mul hDex hY' ((norm_nonneg _).trans hZ) (Real.exp_pos D).le
  calc
    _ ≤ 1+D*Y := hM
    _ ≤ (3+baselMajorant)*(Real.exp D*E) := by linarith only [hbound,hDE]
    _ ≤ Real.exp (3+baselMajorant)*(Real.exp D*E) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      linarith [Real.add_one_le_exp (3+baselMajorant)]
    _ = _ := by dsimp only [D,E]; rw [← Real.exp_add,← Real.exp_add]; congr 1; ring

/-- On an actual regular circle of radius comparable to `n + 2`, the
logarithmic derivative of the zero-free canonical factor is O(n + 2)
uniformly on the full inner disk. The constants do not depend on the zeros. -/
theorem exists_fixedCenterXi_regular_factor (n : ℕ) :
    ∃ R ∈ Ioo (3*((n:ℝ)+2)) (4*((n:ℝ)+2)), ∃ g : ℂ → ℂ,
      ECanonicalDecomp fixedCenterXi g R ∧ (∀ w ∈ sphere (0:ℂ) R, fixedCenterXi w ≠ 0) ∧
      ∀ z : ℂ, ‖z‖ ≤ 2*((n:ℝ)+2) → ‖logDeriv g z‖ ≤ 32*(33+baselMajorant)*((n:ℝ)+2) := by
  let x : ℝ := n+2
  have hx : 1 ≤ x := by dsimp [x]; linarith [Nat.cast_nonneg (α := ℝ) n]
  obtain ⟨R,hR,hs⟩ := exists_fixedCenterXi_regular_radius (a := 3*x) (b := 4*x)
    (by linarith) (by linarith)
  have ha := differentiable_fixedCenterXi.analyticAt
  have hf : AnalyticOnNhd ℂ fixedCenterXi (closedBall 0 R) := fun w _ => ha w
  obtain ⟨g,D⟩ := hf.meromorphicOn.exists_ecanonicalDecomp (by
    intro w
    rw [(ha w).meromorphicOrderAt_eq,ne_eq,ENat.map_eq_top_iff]
    intro h
    have hid := (AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero (w:ℂ) ha).mp h
    have hh := congrFun hid 0
    rw [fixedCenterXi_zero] at hh
    norm_num at hh)
  refine ⟨R,hR,g,D,hs,?_⟩
  let B : ℝ := 3+baselMajorant+(1+4*x)^2+(2*x)^2
  have hB : -1 < B := by
    dsimp only [B]; linarith [baselMajorant_nonneg,sq_nonneg (1+4*x),sq_nonneg (2*x)]
  have hR₁ := hR.1
  have hR₂ := hR.2
  have upper (w : ℂ) (hw : w ∈ sphere 0 R) : ‖fixedCenterXi w‖ ≤ Real.exp B := by
    have hwn : ‖w‖ = R := by simpa [mem_sphere,dist_eq_norm] using hw
    have hcast : ((2*(n+2):ℕ):ℝ) = 2*x := by dsimp [x]; push_cast; ring
    have hb := fixedCenterXi_disk_upper (2*(n+2)) (z := w) (by rw [hcast,hwn]; linarith)
    rw [hcast] at hb
    convert! hb using 2 <;> dsimp only [B] <;> ring
  have lower : Real.exp (-1) ≤ ‖fixedCenterXi 0‖ := by
    rw [fixedCenterXi_zero,Real.exp_neg,norm_div,norm_one,Complex.norm_ofNat,inv_eq_one_div]
    apply one_div_le_one_div_of_le (by norm_num)
    linarith [Real.add_one_le_exp 1]
  intro z hz
  have h := canonical_regular_logDeriv_bound (r := 2*x) (by linarith) (by linarith)
    hB D hf hs upper lower hz
  have hsq : 1 ≤ x^2 := by nlinarith [sq_nonneg (x-1)]
  have hB' : B+1 ≤ (33+baselMajorant)*x^2 := by
    have h₁ : (1+4*x)^2 ≤ (5*x)^2 := by gcongr <;> linarith
    have h₂ := mul_le_mul_of_nonneg_left hsq (by linarith [baselMajorant_nonneg] : 0 ≤ 4+baselMajorant)
    dsimp only [B]; nlinarith only [h₁,h₂]
  have hRpos : 0 < R-2*x := by linarith
  have hden : x^2 ≤ (R-2*x)^2 := by gcongr <;> linarith
  have hcoef : 0 ≤ 32*(33+baselMajorant)*x := by
    exact mul_nonneg (mul_nonneg (by norm_num) (by linarith [baselMajorant_nonneg])) (by linarith)
  apply h.trans
  rw [div_le_iff₀ (sq_pos_of_pos hRpos)]
  apply le_trans _ (mul_le_mul_of_nonneg_left hden hcoef)
  calc
    8*R*(B- -1) ≤ 8*(4*x)*(B+1) := by rw [sub_neg_eq_add]; gcongr <;> linarith
    _ ≤ 8*(4*x)*((33+baselMajorant)*x^2) := mul_le_mul_of_nonneg_left hB' (by linarith)
    _ = _ := by ring

end HilbertPolya.Weil
