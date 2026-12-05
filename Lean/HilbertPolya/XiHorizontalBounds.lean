import HilbertPolya.XiRegularLog
import HilbertPolya.WeilGoodHeights
import HilbertPolya.WeilCanonicalSum
import HilbertPolya.XiDiskLog
import HilbertPolya.RectangularCauchy

noncomputable section
open Complex Filter Metric Set
open scoped Topology
namespace HilbertPolya.Weil

private theorem xiDiskCount_mono {a b : ℝ} (hab : a ≤ b) : xiDiskCount a ≤ xiDiskCount b := by
  classical
  unfold xiDiskCount
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro w hw
    obtain ⟨h,hz⟩ := (mem_diskRoots _ _ _).mp hw
    exact (mem_diskRoots _ _ _).mpr ⟨closedBall_subset_closedBall hab h,hz⟩
  · intros; exact Nat.zero_le _

theorem fixedCenterXi_logDeriv_shift (z : ℂ) :
    logDeriv fixedCenterXi (z-1/2) = logDeriv centeredXi z := by
  have he : 1/2+(z-1/2) = z := by ring
  have hd : HasDerivAt fixedCenterXi (deriv centeredXi z) (z-1/2) := by
    change HasDerivAt (fun v : ℂ => centeredXi (1/2+v)) (deriv centeredXi z) (z-1/2)
    have dc := (differentiable_centeredXi (1/2+(z-1/2))).hasDerivAt.comp
      (z-1/2) ((hasDerivAt_id (z-1/2)).const_add (1/2))
    simpa [fixedCenterXi,he,Function.comp_def] using dc
  rw [logDeriv_apply,logDeriv_apply,hd.deriv]
  simp only [fixedCenterXi,he]

/-- The same circle, regular factor and ordinate serve the entire horizontal
line segment, for both choices of sign and before any Weil test is chosen. -/
theorem xi_horizontal_factors :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, 0 < k → ∃ t ∈ Icc (k:ℝ) (k+1),
    ∃ R : ℝ, 0 < R ∧ ∃ g : ℂ → ℂ, ECanonicalDecomp fixedCenterXi g R ∧
      (∀ w ∈ sphere (0:ℂ) R, fixedCenterXi w ≠ 0) ∧ ∀ z : ℂ, |z.re| ≤ 1 → |z.im| = t →
      centeredXi z ≠ 0 ∧ z-1/2 ∈ ball 0 R ∧
      ‖logDeriv g (z-1/2)‖ +
        ‖∑ w ∈ diskRoots (1/2) R, (analyticOrderNatAt centeredXi w : ℂ) *
          logDeriv (canonicalFactor R (w-1/2)) (z-1/2)‖ ≤ C*t^4 := by
  obtain ⟨B,hB,heights⟩ := xi_good_heights
  obtain ⟨K,hK,hcount⟩ := xi_disk_count_quadratic
  let A := 32*(33+baselMajorant)
  have hA : 0 ≤ A := by dsimp [A]; linarith [baselMajorant_nonneg]
  let C := 3*A+169*K*(1+49*B)
  refine ⟨C,by dsimp [C]; positivity, fun k hk => ?_⟩
  obtain ⟨t,ht,hsep⟩ := heights k
  obtain ⟨R,hR,g,D,hcircle,hg⟩ := exists_fixedCenterXi_regular_factor k
  let x := (k:ℝ)+2
  have hx : 1 ≤ x := by dsimp [x]; linarith [Nat.cast_nonneg (α := ℝ) k]
  have hk' : 1 ≤ (k:ℝ) := by exact_mod_cast hk
  have ht₁ : 1 ≤ t := hk'.trans ht.1
  have hxR : 3*x < R := hR.1
  have hRx : R < 4*x := hR.2
  have hR₀ : 0 < R := by linarith
  refine ⟨t,ht,R,hR₀,g,D,hcircle,?_⟩
  let B' := B*((k:ℝ)+6)^2
  have hB' : 0 < B' := by dsimp only [B']; positivity
  have hNt := hcount (4*(k+2)) (by omega)
  have hcast : ((4*(k+2):ℕ):ℝ) = 4*x := by dsimp only [x]; push_cast; ring
  rw [hcast] at hNt
  have hct : (xiDiskCount R : ℝ) ≤ K*(4*x+1)^2 :=
    (by exact_mod_cast xiDiskCount_mono hRx.le : (xiDiskCount R : ℝ) ≤ xiDiskCount (4*x)) |>.trans hNt
  intro z hRe hIm
  have hd (w : ℂ) (hw : centeredXi w = 0) : 1/B' ≤ ‖z-w‖ := calc
    _ ≤ abs (t-|w.im|) := hsep w hw
    _ ≤ |z.im-w.im| := by rw [← hIm]; exact abs_abs_sub_abs_le _ _
    _ ≤ ‖z-w‖ := Complex.abs_im_le_norm (z-w)
  have hne : centeredXi z ≠ 0 := by
    intro he; have h := hd z he; simp only [sub_self,norm_zero] at h
    linarith [one_div_pos.mpr hB']
  have hzNorm : ‖z-(1/2:ℂ)‖ ≤ 3*x/2 := by
    have hre := abs_le.mp hRe
    have hre' : |z.re-1/2| ≤ 3/2 := abs_le.mpr ⟨by linarith,by linarith⟩
    have h := Complex.norm_le_abs_re_add_abs_im (z-(1/2:ℂ))
    norm_num at h
    rw [hIm] at h
    dsimp only [x]; linarith [ht.2]
  have hs := xi_canonical_sum_bound hR₀ hB' (hzNorm.trans (by linarith)) (fun w hw =>
    hd w ((mem_diskRoots _ _ _).mp hw).2)
  have hreg := hg (z-1/2) (hzNorm.trans (by change 3*x/2 ≤ 2*x; linarith))
  change ‖logDeriv g (z-1/2)‖ ≤ A*x at hreg
  have hx' : x ≤ 3*t := by dsimp only [x]; linarith [ht.1]
  have hy : 4*x+1 ≤ 13*t := by linarith
  have hky : (k:ℝ)+6 ≤ 7*t := by linarith [ht.1]
  have hcount' : (xiDiskCount R : ℝ) ≤ K*(13*t)^2 :=
    hct.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hy _) hK)
  have hquo : 2/R ≤ 1 := (div_le_one hR₀).mpr (by linarith)
  have hst : 1 ≤ t^2 := by nlinarith [sq_nonneg (t-1)]
  have hB'' : 2/R+B' ≤ (1+49*B)*t^2 := by
    have hb : ((k:ℝ)+6)^2 ≤ (7*t)^2 := pow_le_pow_left₀ (by linarith) hky _
    dsimp only [B']; nlinarith only [mul_le_mul_of_nonneg_left hb hB.le,hquo,hst]
  have hS := hs.trans (mul_le_mul hcount' hB'' (by positivity) (by positivity))
  have ht₄ : t ≤ t^4 := by
    calc t = t^1 := (pow_one t).symm
         _ ≤ t^4 := pow_le_pow_right₀ ht₁ (by omega)
  refine ⟨hne,mem_ball_zero_iff.mpr (hzNorm.trans_lt (by linarith)),?_⟩
  have hG := hreg.trans (mul_le_mul_of_nonneg_left (hx'.trans (mul_le_mul_of_nonneg_left ht₄ (by norm_num))) hA)
  dsimp only [C]
  nlinarith only [hG,hS]

/-- A positive, unbounded sequence of heights independent of the test.
Each complete rectangular frame avoids zeros, and the actual xi logarithmic
derivative has a single polynomial majorant on its two horizontal sides. -/
theorem xi_good_horizontal_sequence :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ T : ℕ → ℝ, Tendsto T atTop atTop ∧ (∀ n, 0 < T n) ∧
      (∀ n, ∀ z ∈ rectFrame (-1) 1 (-(T n)) (T n), centeredXi z ≠ 0) ∧
      ∀ (n : ℕ) (z : ℂ), |z.re| ≤ 1 → |z.im| = T n → ‖logDeriv centeredXi z‖ ≤ C*(T n)^4 := by
  classical
  obtain ⟨C,hC,h⟩ := xi_horizontal_factors
  choose T hT R hR g D hcircle hline using (fun n : ℕ => h (n+1) (by omega))
  have hpos (n : ℕ) : 0 < T n := lt_of_lt_of_le (by positivity : 0 < ((n+1:ℕ):ℝ)) (hT n).1
  have hlim : Tendsto T atTop atTop := tendsto_atTop_mono
    (fun n : ℕ => (Nat.cast_le.mpr (Nat.le_succ n)).trans (hT n).1)
    tendsto_natCast_atTop_atTop
  refine ⟨C,hC,T,hlim,hpos,?_,?_⟩
  · intro n z hz he
    have hk := Complex.mem_reProdIm.mp hz.1
    have hRe : |z.re| ≤ 1 := abs_le.mpr hk.1
    have hstrip := abs_le.mp (centeredXi_root_in_strip he)
    rcases hz.2 with hneg | hplus | hlo | hup
    · linarith
    · linarith
    · apply (hline n z hRe (by rw [hlo,abs_neg,abs_of_pos (hpos n)])).1 he
    · apply (hline n z hRe (by rw [hup,abs_of_pos (hpos n)])).1 he
  · intro n z hRe hIm
    obtain ⟨hne,hz,hbound⟩ := hline n z hRe hIm
    have he : fixedCenterXi (z-1/2) = centeredXi z := by unfold fixedCenterXi; congr 1; ring
    have hd := fixedCenterXi_disk_logDeriv (hR n) (D n) (hcircle n) hz (by rwa [he])
    rw [← fixedCenterXi_logDeriv_shift z,hd]
    exact (norm_sub_le _ _).trans hbound

end HilbertPolya.Weil
