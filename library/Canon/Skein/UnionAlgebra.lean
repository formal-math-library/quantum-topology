/-
The skein module as an algebra under disjoint union.
-/
import Canon.Skein.Module
import Mathlib.Algebra.Algebra.Defs

/-!
# The skein module as an algebra under disjoint union

At `A = ±1` the Kauffman bracket skein module of an oriented 3-manifold is a commutative algebra:
the product of the classes of two disjoint framed links is the class of their union, and the
class of the empty link is the unit.  No formula gives this product on the module; that it exists
is a theorem, which rests on the fact that crossings may be changed at `A = ±1`.

So the algebra is described here by a property.  A linear map `e` from the skein module to a
commutative algebra `V` *respects disjoint union* when it sends the class of the empty link to
`1` and the class of the union of two disjoint framed links to the product of their images; the
count of components `[L] ↦ (-2) ^ k` at `A = -1` is such a map, in every manifold.  The algebra
`V` together with a linear isomorphism `e` of the skein module onto `V` which respects disjoint
union is the skein module *as an algebra under disjoint union*: the product of `V` carried back
along `e` is a product on the skein module with `[L] [L'] = [L ∪ L']` for disjoint `L`, `L'`.

## Main definitions

* `Skein.SkeinModule.IsUnionHom e`: the linear map `e` from the skein module to a commutative
  algebra sends the empty link to `1` and disjoint unions to products.
* `Skein.SkeinModule.IsUnionAlgebra e`: the linear isomorphism `e` makes the skein module the
  commutative algebra `V` under disjoint union.
-/

open scoped Manifold ContDiff

namespace Skein

/-- The linear map `e` from the Kauffman bracket skein module of `M` over `R` at `A` to a
commutative `R`-algebra `V` respects disjoint union: `e` sends the class of the empty link to
`1`, and whenever two framed links `L` and `L'` are disjoint and `L''` is their union, `e` sends
the class of `L''` to the product of the images of the classes of `L` and `L'`.  The two links
must be disjoint: a framed link is not the product of its class with itself. -/
def SkeinModule.IsUnionHom {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
    {o : Manifold.Orientation I M} {R : Type*} [CommRing R] {A : Rˣ}
    {V : Type*} [CommRing V] [Algebra R V] (e : SkeinModule o R A →ₗ[R] V) : Prop :=
  e (SkeinModule.mk o R A ∅) = 1 ∧
    ∀ L L' L'' : FramedLink I M, Disjoint (L : Set M) (L' : Set M) →
      (L'' : Set M) = (L : Set M) ∪ (L' : Set M) →
      e (SkeinModule.mk o R A L'') = e (SkeinModule.mk o R A L) * e (SkeinModule.mk o R A L')

/-- The skein module of `M` as a commutative algebra under disjoint union.  The linear isomorphism
`e` from the Kauffman bracket skein module of `M` over `R` at `A` onto a commutative `R`-algebra
`V` makes the skein module an algebra under disjoint union: `e` sends the class of the empty link
to `1`, and whenever two framed links `L` and `L'` are disjoint and `L''` is their union, `e`
sends the class of `L''` to the product of the images of the classes of `L` and `L'`.  The
product of `V` carried back by `e` is then a commutative and associative product on the skein
module, in which the product of two disjoint links is their union and the empty link is the
identity; with it the skein module is the skein algebra of `M`.  That such an isomorphism
exists for a 3-manifold when `A = ±1` is not part of this definition: it is a theorem of the
sources, which rests on the change of crossings and on moving two links apart.

See more: bullock-characters p.3
Convention: a commutative ring, algebra (Mathlib's) and linear isomorphism of the skein module onto it, its product carried back being the sources'; any unit `A` of any commutative ring (sources: `A = -1` over ℂ; elsewhere there may be no such iso, as for the thickened torus at a primitive 12th root of unity). -/
def SkeinModule.IsUnionAlgebra {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
    {o : Manifold.Orientation I M} {R : Type*} [CommRing R] {A : Rˣ}
    {V : Type*} [CommRing V] [Algebra R V] (e : SkeinModule o R A ≃ₗ[R] V) : Prop :=
  SkeinModule.IsUnionHom (e : SkeinModule o R A →ₗ[R] V)

end Skein
