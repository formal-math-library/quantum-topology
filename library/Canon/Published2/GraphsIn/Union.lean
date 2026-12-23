/-
The empty ribbon graph, and unions of ribbon graphs in 3-manifolds.
-/
import Canon.Lemmas.Links2.GraphsIn.Map
import Canon.Lemmas.Links2.GraphsIn.Union

/-!
# Unions of ribbon graphs

## Main definitions

* `Published2.GraphsIn.empty o`: the empty ribbon graph of the oriented manifold `(M, o)`.
* `Published2.GraphsIn.union T T' h`: the union of two ribbon graphs of `M` without common points.
* `Published2.GraphsIn.disjointUnion T T'`: the disjoint union of a ribbon graph of `M` and one of
  `M'`, a ribbon graph of the disjoint union of `M` and `M'`.
-/

namespace Published2.GraphsIn

open CategoryTheory MonoidalCategory Set RibbonGraphB
open scoped ContDiff Manifold Topology

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {M' : Type*} [TopologicalSpace M'] [ChartedSpace H M'] [IsManifold I ∞ M']
  {o : Manifold.Orientation I M} {o' : Manifold.Orientation I M'}

/-- The empty ribbon graph `∅` of the oriented manifold `(M, o)`: it has no ribbon, no annulus and
no coupon.

See more: turaev-virelizier-3-dimensional-homotopy p.11 -/
def empty (o : Manifold.Orientation I M) : InManifold C o where
  carrier := ∅
  strands := ∅
  coupons := ∅
  exists_drawing := Or.inl ⟨rfl, rfl, rfl⟩

/-- The union `T ∪ T'` of two coloured ribbon graphs of the oriented 3-manifold `M` that have no
common point.  Its ribbons, annuli and coupons are those of `T` and those of `T'`, with their
colours, directions and framings.

See more: turaev-virelizier-3-dimensional-homotopy p.44
Convention: defined for graphs without common points in a Hausdorff manifold. -/
def union [T2Space M] (T T' : InManifold C o) (h : Disjoint T.support T'.support) :
    InManifold C o where
  carrier := T.carrier ∪ T'.carrier
  strands := T.strands ∪ T'.strands
  coupons := T.coupons ∪ T'.coupons
  exists_drawing := by
    obtain rfl | ⟨P, rfl⟩ := T.eq_void_or_exists_graph_eq
    · simpa only [InManifold.void, empty_union] using T'.exists_drawing
    obtain rfl | ⟨Q, rfl⟩ := T'.eq_void_or_exists_graph_eq
    · simpa only [InManifold.void, union_empty] using P.graph.exists_drawing
    rw [P.support_graph, Q.support_graph] at h
    exact Or.inr (exists_drawing_union P Q h)

/-- The disjoint union `T ⊔ T'` of a coloured ribbon graph `T` of the oriented 3-manifold `M` and a
coloured ribbon graph `T'` of the oriented 3-manifold `M'`: the ribbon graph of the disjoint union
of `M` and `M'` which is `T` in `M` and `T'` in `M'`.

See more: haioun-wrt-boundary-crane-yetter p.23
Convention: the union of the images of the two graphs under the inclusions of `M` and `M'`. -/
noncomputable def disjointUnion [T2Space M] [T2Space M'] (T : InManifold C o)
    (T' : InManifold C o') : InManifold C (o.sum o') :=
  union (map T Sum.inl (embedsNear_inl o o' T.support))
    (map T' Sum.inr (embedsNear_inr o o' T'.support)) (disjoint_support_map T T')

end Published2.GraphsIn
