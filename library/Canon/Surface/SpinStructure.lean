/-
Spin structures on surfaces, as mod 2 classes on the bundle of nonzero tangent vectors.
-/
import Canon.Manifold.Orientation
import Canon.Manifold.PuncturedTangentBundle
import Canon.FundamentalGroup.FreeLoop

/-!
# Spin structures on surfaces

A spin structure on a surface `S` is a double covering of its unit tangent bundle that
is nontrivial on each fibre.  Isomorphism classes of such coverings are the classes in
`H¹(T¹S; ℤ/2)` whose restriction to each fibre is the generator, and a mod 2 class on a connected
space is a homomorphism from its fundamental group to `{±1}`.  This file takes that form of the
definition, with the bundle of nonzero tangent vectors in place of the unit tangent bundle, so
that no Riemannian metric is needed.  The definition is made for connected surfaces only, as the
group at one base vector sees one component.  Spin structures exist on orientable surfaces alone,
so orientability is part of the data; compactness is not asked.

## Main definitions

* `Surface.fibreCircle v e h`: the circle `z ↦ (Re z) v + (Im z) e` in the fibre through the
  nonzero tangent vector `v`.
* `Surface.SpinStructureB I S v₀`: spin structures on the connected surface `S`, as
  homomorphisms `π₁(T⁰S, v₀) →* ℤˣ` with value `-1` on the fibre circles; there are none unless
  `S` is orientable.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Surface

open Manifold Manifold.PuncturedTangentBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) (S : Type*) [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I 1 S]

variable {I S} in
omit [IsManifold I 1 S] in
/-- A combination `a • w + b • e` of two linearly independent tangent vectors is nonzero as soon
as `(a, b)` is a point of the unit circle. -/
theorem combination_ne_zero {x : S} {w e : TangentSpace I x}
    (h : LinearIndependent ℝ ![w, e]) (z : Circle) :
    (z : ℂ).re • w + (z : ℂ).im • e ≠ 0 := by
  intro h0
  have h1 := LinearIndependent.pair_iff.1 h _ _ h0
  have h2 : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
    have h3 := Circle.normSq_coe z
    rw [Complex.normSq_apply] at h3
    nlinarith [h3]
  rw [h1.1, h1.2] at h2
  norm_num at h2

variable {I S} in
/-- The circle in the fibre of the bundle of nonzero tangent vectors through the nonzero tangent
vector `v = (x, w)`, in the direction of a tangent vector `e` at `x` that is not proportional
to `w`: the map `z ↦ (x, (Re z) • w + (Im z) • e)` from the unit circle of `ℂ`.  It passes through
`v` at `z = 1` and turns once around the origin of the tangent plane. -/
def fibreCircle (v : PuncturedTangentBundle I S) (e : TangentSpace I v.1.1)
    (h : LinearIndependent ℝ ![v.1.2, e]) : C(Circle, PuncturedTangentBundle I S) where
  toFun z := ⟨⟨v.1.1, (z : ℂ).re • v.1.2 + (z : ℂ).im • e⟩, combination_ne_zero h z⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    refine (FiberBundle.continuous_totalSpaceMk E (TangentSpace I : S → Type _) v.1.1).comp ?_
    have h1 : Continuous fun z : Circle => (z : ℂ).re :=
      Complex.continuous_re.comp continuous_subtype_val
    have h2 : Continuous fun z : Circle => (z : ℂ).im :=
      Complex.continuous_im.comp continuous_subtype_val
    exact (h1.smul continuous_const).add (h2.smul continuous_const)

attribute [local instance] FiniteDimensional.of_fact_finrank_eq_two

/-- A spin structure on the connected surface `S`, a manifold modelled on a real vector space of
dimension `2`, in cohomological form: a homomorphism `ξ` from the fundamental group of the bundle
of nonzero tangent vectors of `S`, based at a nonzero tangent vector `v₀`, to the group `{1, -1}`
of units of `ℤ`, whose value is `-1` on the circle in every fibre.  Precisely, for every nonzero
tangent vector `v`, every tangent vector `e` at the same point that is not proportional to `v`,
and every element `g` of the fundamental group that represents the free loop
`z ↦ (Re z) v + (Im z) e` in the fibre through `v`, one has `ξ g = -1`.  The surface is
orientable, as the spin group covers the rotations only; no orientation is chosen, the condition
being the same for both.  A non-orientable surface has no spin structure, although its bundle of
nonzero tangent vectors may have classes with these values.

A homomorphism `π₁(T⁰S, v₀) →* ℤˣ` is a class in `H¹(T⁰S; ℤ/2)` as `S` is connected, and the
condition says that it restricts to the generator of `H¹` of each fibre (a punctured plane).  On a
surface with several components the group at one base vector would see one component only, so
connectedness is a hypothesis of the definition; spin structures on any surface, as double
coverings, are `Manifold.IsSpinStructure`.

See more: klug-arf-proper-link p.21
See more: bonahon-wong-representations-I p.11
Convention: connectedness is a hypothesis, as in Klug; closedness is not asked, which is wider; a non-orientable surface, outside the sources, gets the empty type; nonzero vectors replace unit ones and a class is given by its values on loops, Klug's frame-to-vector map being a bijection. -/
@[ext]
structure SpinStructureB [Fact (Module.finrank ℝ E = 2)] [ConnectedSpace S]
    (v₀ : PuncturedTangentBundle I S) where
  /-- The mod 2 class of the spin structure, as a homomorphism from the fundamental group of the
  bundle of nonzero tangent vectors to `{1, -1}`. -/
  toMonoidHom : FundamentalGroup (PuncturedTangentBundle I S) v₀ →* ℤˣ
  /-- The class restricts to the generator on each fibre: its value is `-1` on every element
  that represents a fibre circle. -/
  map_fibreCircle : ∀ (v : PuncturedTangentBundle I S) (e : TangentSpace I v.1.1)
      (h : LinearIndependent ℝ ![v.1.2, e])
      (g : FundamentalGroup (PuncturedTangentBundle I S) v₀),
      FundamentalGroup.RepresentsLoop g (fibreCircle v e h) → toMonoidHom g = -1
  /-- The surface is orientable. -/
  isOrientable : Manifold.IsOrientableB I S

end Surface
