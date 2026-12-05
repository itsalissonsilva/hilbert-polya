import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.Complex.RemovableSingularity

noncomputable section
open Complex MeasureTheory Set
namespace HilbertPolya.Weil

private def vertex (x y : ℝ) : ℂ := x+y*I

private def edge (f : ℂ → ℂ) (c v : ℂ) (a b : ℝ) :=
  ∫ t in a..b, v * f (c+(t:ℂ)*v)

def rectBoundary (f : ℂ → ℂ) (a b c d : ℝ) :=
  edge f (c*I) 1 a b - edge f (d*I) 1 a b + edge f b I c d - edge f a I c d

private theorem edge_recip {c v p k : ℂ} (hk : k ≠ 0) {a b : ℝ}
    (h : ∀ t ∈ uIcc a b, k*(c+(t:ℂ)*v-p) ∈ slitPlane) :
    edge (fun z => (z-p)⁻¹) c v a b =
      log (k*(c+(b:ℂ)*v-p)) - log (k*(c+(a:ℂ)*v-p)) := by
  let P (t : ℝ) := c+(t:ℂ)*v-p
  have hp (t : ℝ) (ht : t ∈ uIcc a b) : P t ≠ 0 := by
    intro hz
    have := slitPlane_ne_zero (h t ht)
    change k*P t ≠ 0 at this
    simp [hz] at this
  have hd (t : ℝ) (ht : t ∈ uIcc a b) :
      HasDerivAt (fun x : ℝ => log (k*P x)) (v*(P t)⁻¹) t := by
    have hf : HasDerivAt P v t := by
      simpa [P] using (((((hasDerivAt_id t).ofReal_comp).mul_const v).const_add c).sub_const p)
    have hlog := (Complex.hasDerivAt_log (h t ht)).comp t (hf.const_mul k)
    change HasDerivAt (fun x : ℝ => log (k*P x)) ((k*P t)⁻¹*(k*v)) t at hlog
    convert hlog using 1
    change v*(P t)⁻¹ = (k*P t)⁻¹*(k*v)
    field_simp [hk,hp t ht]
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt hd
  exact (continuousOn_const.mul ((by fun_prop : Continuous P).continuousOn.inv₀ hp)).intervalIntegrable

/-- Each interior simple pole contributes exactly one counterclockwise turn.
The log branch on the left edge is rotated by pi. -/
theorem rectBoundary_recip (p : ℂ) {a b c d : ℝ}
    (ha : a < p.re) (hb : p.re < b) (hc : c < p.im) (hd : p.im < d) :
    rectBoundary (fun z => (z-p)⁻¹) a b c d = 2*(Real.pi:ℂ)*I := by
  have hH (y : ℝ) (hy : y ≠ p.im) :
      edge (fun z => (z-p)⁻¹) (y*I) 1 a b =
        log (vertex b y - p) - log (vertex a y - p) := by
    simpa [vertex, add_comm] using (edge_recip (p := p) (c := y*I) (v := 1) (k := 1)
      one_ne_zero (a := a) (b := b) (fun t _ => mem_slitPlane_iff.mpr (Or.inr (by
        simpa [Complex.sub_im,Complex.add_im] using sub_ne_zero.mpr hy))))
  have hR : edge (fun z => (z-p)⁻¹) b I c d =
      log (vertex b d-p)-log (vertex b c-p) := by
    simpa [vertex] using (edge_recip (p := p) (c := b) (v := I) (k := 1)
      one_ne_zero (a := c) (b := d) (fun t _ => mem_slitPlane_iff.mpr (Or.inl (by
        simpa [Complex.sub_re,Complex.add_re] using sub_pos.mpr hb))))
  have hL : edge (fun z => (z-p)⁻¹) a I c d =
      log (-(vertex a d-p))-log (-(vertex a c-p)) := by
    simpa [vertex] using (edge_recip (p := p) (c := a) (v := I) (k := -1)
      (by norm_num) (a := c) (b := d) (fun t _ => mem_slitPlane_iff.mpr (Or.inl (by
        simpa [Complex.sub_re,Complex.add_re] using sub_pos.mpr ha))))
  have hlow : (vertex a c-p).im < 0 := by simpa [vertex,Complex.sub_im,Complex.add_im] using sub_neg.mpr hc
  have hhigh : 0 < (vertex a d-p).im := by simpa [vertex,Complex.sub_im,Complex.add_im] using sub_pos.mpr hd
  have upper (x : ℂ) (h : 0 < x.im) : log (-x) = log x - Real.pi*I := by
    apply Complex.ext <;> simp [Complex.log_re,Complex.log_im,Complex.sub_re,Complex.sub_im,
      arg_neg_eq_arg_sub_pi_of_im_pos h]
  have lower (x : ℂ) (h : x.im < 0) : log (-x) = log x + Real.pi*I := by
    apply Complex.ext <;> simp [Complex.log_re,Complex.log_im,Complex.add_re,Complex.add_im,
      arg_neg_eq_arg_add_pi_of_im_neg h]
  rw [rectBoundary,hH c hc.ne,hH d hd.ne',hR,hL,upper _ hhigh,lower _ hlow]
  ring

theorem rectBoundary_zero {F : ℂ → ℂ} {a b c d : ℝ}
    (h : DifferentiableOn ℂ F (uIcc a b ×ℂ uIcc c d)) : rectBoundary F a b c d = 0 := by
  have hre (x y : ℝ) : (vertex x y).re = x := by simp [vertex,Complex.add_re]
  have him (x y : ℝ) : (vertex x y).im = y := by simp [vertex,Complex.add_im]
  have H := Complex.integral_boundary_rect_eq_zero_of_differentiableOn F (vertex a c) (vertex b d)
    (by simpa only [hre,him] using h)
  simpa only [rectBoundary,edge,mul_one,one_mul,add_comm ((c:ℂ)*I),add_comm ((d:ℂ)*I),
    intervalIntegral.integral_const_mul,hre,him,smul_eq_mul] using H

private theorem edge_cauchy (F : ℂ → ℂ) (hF : Differentiable ℂ F) {p c v : ℂ} {a b : ℝ}
    (hne : ∀ t ∈ uIcc a b, c+(t:ℂ)*v ≠ p) :
    edge (fun z => F z/(z-p)) c v a b = edge (dslope F p) c v a b +
      F p * edge (fun z => (z-p)⁻¹) c v a b := by
  let line (t : ℝ) := c+(t:ℂ)*v
  have hds : Differentiable ℂ (dslope F p) := by
    rw [← differentiableOn_univ,Complex.differentiableOn_dslope Filter.univ_mem]
    exact hF.differentiableOn
  have hL : Continuous line := by dsimp [line]; fun_prop
  have h₁ : IntervalIntegrable (fun t : ℝ => v * dslope F p (line t)) volume a b :=
    (continuous_const.mul (hds.continuous.comp hL)).intervalIntegrable ..
  have h₂ : IntervalIntegrable (fun t : ℝ => F p * (v*(line t-p)⁻¹)) volume a b :=
    (continuousOn_const.mul (continuousOn_const.mul
      ((hL.sub continuous_const).continuousOn.inv₀ fun t ht => sub_ne_zero.mpr (hne t ht)))).intervalIntegrable
  dsimp only [edge]
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add h₁ h₂]
  apply intervalIntegral.integral_congr
  intro t ht
  change v*(F (line t)/(line t-p)) = v*dslope F p (line t) + F p*(v*(line t-p)⁻¹)
  rw [dslope_of_ne _ (hne t ht),slope_def_field]
  ring

/-- Cauchy's integral formula with an arbitrary entire numerator on the
rectangles used for shifting the logarithmic derivative. -/
theorem rectBoundary_cauchy (F : ℂ → ℂ) (hF : Differentiable ℂ F) (p : ℂ)
    {a b c d : ℝ} (ha : a < p.re) (hb : p.re < b) (hc : c < p.im) (hd : p.im < d) :
    rectBoundary (fun z => F z/(z-p)) a b c d = 2*(Real.pi:ℂ)*I*F p := by
  have hH (y : ℝ) (h : y ≠ p.im) : ∀ x ∈ uIcc a b, (y:ℂ)*I+(x:ℂ)*1 ≠ p := by
    intro x _ he
    apply h
    simpa [Complex.add_im] using congrArg Complex.im he
  have hV (x : ℝ) (h : x ≠ p.re) : ∀ y ∈ uIcc c d, (x:ℂ)+(y:ℂ)*I ≠ p := by
    intro y _ he
    apply h
    simpa [Complex.add_re] using congrArg Complex.re he
  have hds : Differentiable ℂ (dslope F p) := by
    rw [← differentiableOn_univ,Complex.differentiableOn_dslope Filter.univ_mem]
    exact hF.differentiableOn
  have hzero := rectBoundary_zero (a := a) (b := b) (c := c) (d := d) hds.differentiableOn
  have hres := rectBoundary_recip p ha hb hc hd
  dsimp only [rectBoundary] at hzero hres ⊢
  rw [edge_cauchy F hF (hH c hc.ne),edge_cauchy F hF (hH d hd.ne'),
    edge_cauchy F hF (hV b hb.ne'),edge_cauchy F hF (hV a ha.ne)]
  linear_combination hzero + F p*hres

/-- The closed frame of the rectangle with ordered endpoints. -/
def rectFrame (a b c d : ℝ) : Set ℂ :=
  {z | z ∈ Icc a b ×ℂ Icc c d ∧ (z.re = a ∨ z.re = b ∨ z.im = c ∨ z.im = d)}

/-- Split a finite sum on the four edges. The singular terms need only be
continuous on the frame. -/
theorem rectBoundary_split {ι : Type*} (S : Finset ι) (G H : ℂ → ℂ) (P : ι → ℂ → ℂ)
    {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (hH : ContinuousOn H (rectFrame a b c d))
    (hP : ∀ w ∈ S, ContinuousOn (P w) (rectFrame a b c d))
    (hEq : ∀ z ∈ rectFrame a b c d, G z = H z + ∑ w ∈ S, P w z) :
    rectBoundary G a b c d = rectBoundary H a b c d +
      ∑ w ∈ S, rectBoundary (P w) a b c d := by
  have E (x v : ℂ) (l r : ℝ)
      (hm : MapsTo (fun t : ℝ => x+(t:ℂ)*v) (uIcc l r) (rectFrame a b c d)) :
      edge G x v l r = edge H x v l r + ∑ w ∈ S, edge (P w) x v l r := by
    let q (t : ℝ) := x+(t:ℂ)*v
    have hq : Continuous q := by dsimp [q]; fun_prop
    have h₁ : IntervalIntegrable (fun t : ℝ => v * H (q t)) volume l r :=
      (continuousOn_const.mul (hH.comp hq.continuousOn hm)).intervalIntegrable
    have h₂ (w : ι) (hw : w ∈ S) : IntervalIntegrable (fun t : ℝ => v * P w (q t)) volume l r :=
      (continuousOn_const.mul ((hP _ hw).comp hq.continuousOn hm)).intervalIntegrable
    have hsum : IntervalIntegrable (fun t => ∑ w ∈ S, v * P w (q t)) volume l r := by
      exact (continuousOn_finsetSum S (fun w hw => continuousOn_const.mul
        ((hP w hw).comp hq.continuousOn hm))).intervalIntegrable
    change (∫ t in l..r, v * G (q t)) = _
    calc
      _ = ∫ t in l..r, v * H (q t) + ∑ w ∈ S, v * P w (q t) := by
        apply intervalIntegral.integral_congr
        intro t ht
        change v * G (q t) = v * H (q t) + ∑ w ∈ S, v * P w (q t)
        rw [hEq (q t) (hm ht),mul_add,Finset.mul_sum]
      _ = _ := by
        rw [intervalIntegral.integral_add h₁ hsum,
          intervalIntegral.integral_finsetSum h₂]
        rfl
  have hbottom : MapsTo (fun t : ℝ => (c:ℂ)*I+(t:ℂ)*1) (uIcc a b) (rectFrame a b c d) := by
    intro t ht
    have ht' := (uIcc_of_le hab) ▸ ht
    simpa [rectFrame, Complex.mem_reProdIm,Complex.add_re,Complex.add_im,hcd] using ht'
  have htop : MapsTo (fun t : ℝ => (d:ℂ)*I+(t:ℂ)*1) (uIcc a b) (rectFrame a b c d) := by
    intro t ht
    have ht' := (uIcc_of_le hab) ▸ ht
    simpa [rectFrame, Complex.mem_reProdIm,Complex.add_re,Complex.add_im,hcd] using ht'
  have hright : MapsTo (fun t : ℝ => (b:ℂ)+(t:ℂ)*I) (uIcc c d) (rectFrame a b c d) := by
    intro t ht
    have ht' := (uIcc_of_le hcd) ▸ ht
    simpa [rectFrame, Complex.mem_reProdIm,Complex.add_re,Complex.add_im,hab] using ht'
  have hleft : MapsTo (fun t : ℝ => (a:ℂ)+(t:ℂ)*I) (uIcc c d) (rectFrame a b c d) := by
    intro t ht
    have ht' := (uIcc_of_le hcd) ▸ ht
    simpa [rectFrame, Complex.mem_reProdIm,Complex.add_re,Complex.add_im,hab] using ht'
  unfold rectBoundary
  rw [E _ _ _ _ hbottom,E _ _ _ _ htop,E _ _ _ _ hright,E _ _ _ _ hleft]
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib]
  ring

end HilbertPolya.Weil
