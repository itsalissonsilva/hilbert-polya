import HilbertPolya.Weil
import HilbertPolya.Completion
import HilbertPolya.Stone

noncomputable section
open UniformSpace
open scoped Topology

namespace HilbertPolya.Weil

/-- The algebraic identities for the integrals and sum defining the Weil form.
The separate hypothesis `Positive` is its arithmetic sign statement. -/
class FormLaws : Prop where
  hermitian (f g : tests) : star (form g.val f.val) = form f.val g.val
  add_left (f g h : tests) : form (f.val + g.val) h.val =
    form f.val h.val + form g.val h.val
  smul_left (f g : tests) (c : ℂ) : form (c • f.val) g.val =
    star c * form f.val g.val

/-- A separate carrier gives test vectors their Weil uniformity. The subtype
of the full function space also has a pointwise-convergence uniformity. -/
def TestVector := ↥tests

instance : AddCommGroup TestVector := inferInstanceAs (AddCommGroup ↥tests)
instance : Module ℂ TestVector := inferInstanceAs (Module ℂ ↥tests)

def asTest (v : TestVector) : tests := v

def shift (t : ℝ) : TestVector ≃ₗ[ℂ] TestVector := translateTest t

variable [FormLaws] [Fact Positive]

scoped instance formCore : PreInnerProductSpace.Core ℂ TestVector where
  inner f g := form (asTest f).val (asTest g).val
  conj_inner_symm := FormLaws.hermitian
  re_inner_nonneg := (Fact.out : Positive)
  add_left := FormLaws.add_left
  smul_left := FormLaws.smul_left

scoped instance testSeminorm : SeminormedAddCommGroup TestVector :=
  InnerProductSpace.Core.toSeminormedAddCommGroup (𝕜 := ℂ)

scoped instance testInner : InnerProductSpace ℂ TestVector := .ofCore formCore

/-- The separated Hilbert completion of the concrete prime-side form. -/
abbrev Space := Completion TestVector

theorem embed_norm_sq (f : TestVector) :
    ‖FormCompletion.embed f‖ ^ 2 = (form (asTest f).val (asTest f).val).re := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), FormCompletion.inner_embed]
  rfl

theorem translateTest_norm (t : ℝ) (f : TestVector) : ‖shift t f‖ = ‖f‖ := by
  change Real.sqrt (form (translate t (asTest f).val) (translate t (asTest f).val)).re = _
  rw [form_translate]
  rfl

/-- Log translation on the prime-side completion. -/
def dilation (t : ℝ) : Space ≃ₗᵢ[ℂ] Space :=
  FormCompletion.extend (shift t) (translateTest_norm t)

theorem dilation_embed (t : ℝ) (f : TestVector) :
    dilation t (FormCompletion.embed f) = FormCompletion.embed (shift t f) :=
  FormCompletion.extend_embed _ _ _

/-- Positivity bounds the real Weil correlation along the entire dilation orbit
by its value at the origin, including when the test has zero Weil norm. -/
theorem abs_re_form_translate_le_self [FormLaws] [Fact Positive] (f : tests) (t : ℝ) :
    |(form (translate t f.val) f.val).re| ≤ (form f.val f.val).re := by
  let v : TestVector := f
  let x : Space := FormCompletion.embed v
  have hpair : inner ℂ (dilation t x) x = form (translate t f.val) f.val := by
    dsimp only [x]
    rw [dilation_embed, FormCompletion.inner_embed] <;> rfl
  calc
    |(form (translate t f.val) f.val).re| ≤ ‖inner ℂ (dilation t x) x‖ := by
      rw [hpair]
      exact Complex.abs_re_le_norm _
    _ ≤ ‖dilation t x‖ * ‖x‖ := norm_inner_le_norm (𝕜 := ℂ) _ _
    _ = ‖x‖ ^ 2 := by rw [(dilation t).norm_map, pow_two]
    _ = (form f.val f.val).re := embed_norm_sq v

theorem dilation_zero (x : Space) : dilation 0 x = x := by
  apply FormCompletion.extend_zero shift translateTest_norm _ x
  intro f
  apply Subtype.ext
  funext u
  exact congrArg (asTest f).val (sub_zero u)

theorem dilation_add (s t : ℝ) (x : Space) :
    dilation (s + t) x = dilation s (dilation t x) := by
  apply FormCompletion.extend_add shift translateTest_norm _ s t x
  exact fun a b f => Subtype.ext (translate_add a b (asTest f).val)

theorem dilation_continuous
    (horbit : ∀ f : TestVector, Continuous (fun t : ℝ => shift t f)) (x : Space) :
    Continuous (fun t => dilation t x) :=
  FormCompletion.continuous_orbit _ _ horbit x

/-- The maximal strong log-dilation generator, defined on the prime-side space. -/
def generator : Space →ₗ.[ℂ] Space := StrongGenerator.operator dilation

theorem mem_generator_graph (x y : Space) :
    (x, y) ∈ generator.graph ↔
      HasDerivAt (fun t : ℝ => dilation t x) ((-Complex.I) • y) 0 :=
  StrongGenerator.mem_graph _ _ _

theorem generator_isSelfAdjoint
    (horbit : ∀ f : TestVector, Continuous (fun t : ℝ => shift t f)) :
    IsSelfAdjoint generator :=
  StrongGenerator.isSelfAdjoint dilation dilation_zero dilation_add (dilation_continuous horbit)

end HilbertPolya.Weil
