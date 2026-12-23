/-
The product of the skein module under disjoint union.
-/
import Canon.Skein.UnionAlgebra

/-!
# The product of the skein module under disjoint union

At `A = -1` the Kauffman bracket skein module of an oriented 3-manifold is a commutative algebra,
the skein algebra at `A = -1`: the product of two links is their union, once the two links have
been placed disjointly, and the empty link is the unit.  No formula gives the product of two
arbitrary links, since placing them disjointly is a matter of general position, so the product is
described here by a property of a bilinear map on the skein module.

## Main definitions

* `Skein.SkeinModule.IsUnionProduct μ`: the bilinear map `μ` on the skein module is the product
  under disjoint union, for which the skein module is a commutative algebra.
-/

open scoped Manifold ContDiff

universe uM uR

namespace Skein

/-- The bilinear map `μ` on the Kauffman bracket skein module of the oriented manifold `M`, over
`R` at the unit `A`, is the **product under disjoint union**: the product of the classes of two
disjoint framed links is the class of their union, and with `μ` as multiplication the skein
module is a commutative algebra whose unit is the class of the empty link.  For the complex
numbers and `A = -1` the skein module with this product is the Kauffman bracket skein algebra at
`A = -1` of the 3-manifold `M`.

In full: there are a commutative `R`-algebra `V` and a linear isomorphism `e` of the skein module
onto `V` which makes the skein module an algebra under disjoint union
(`Skein.SkeinModule.IsUnionAlgebra`), so that `e` sends the class of the empty link to `1` and
the class of the union of two disjoint framed links to the product of their images, and `e`
carries `μ` to the product of `V`.

See more: przytycki-sikora-skein-algebras-surfaces p.4
Convention: the ring is any commutative ring and `A` any unit, the source's cases being `A = 1` and `A = -1`; `M` is any oriented manifold; the product is a bilinear map with a property, no formula being given for links that meet. That it exists in a 3-manifold at `A = ±1` is a theorem. -/
def SkeinModule.IsUnionProduct {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type uM} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
    {o : Manifold.Orientation I M} {R : Type uR} [CommRing R] {A : Rˣ}
    (μ : SkeinModule o R A →ₗ[R] SkeinModule o R A →ₗ[R] SkeinModule o R A) : Prop :=
  ∃ (V : Type (max uM uR)) (_ : CommRing V) (_ : Algebra R V) (e : SkeinModule o R A ≃ₗ[R] V),
    SkeinModule.IsUnionAlgebra e ∧ ∀ x y, e (μ x y) = e x * e y

end Skein
