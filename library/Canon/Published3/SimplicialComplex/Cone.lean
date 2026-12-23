/-
Cones over simplicial complexes.
-/
import Mathlib.AlgebraicTopology.SimplicialComplex.Basic
import Mathlib.Data.Finset.Option

/-!
# Cones over simplicial complexes

A simplicial complex becomes a cone by joining all its simplices to one new vertex, the apex.  A
triangulation of a polygon, or of a ball, is obtained in this way from one of its boundary.  If the
boundary of a manifold is triangulated, a cone over it can be attached to the manifold.

## Main definitions

* `Published3.complexCone K`: the cone over the complex `K`.
* `Published3.coneOff K L`: the complex `K` with its subcomplex `L` coned off.
-/

namespace Published3

variable {V : Type*}

/-- The **cone** over the simplicial complex `K`.  Its vertices are those of `K` and one new vertex
`none`, the apex.  Its simplices are those of `K`, the apex alone, and the simplices spanned by the
apex and the vertices of a simplex of `K`.

See more: fnop-foundations-four-manifolds p.21
See more: izmestiev-joswig-branched-coverings-triangulations p.9
Convention: the cone over the complex without simplices is the apex alone. -/
def complexCone (K : PreAbstractSimplicialComplex V) :
    PreAbstractSimplicialComplex (Option V) where
  faces := {s | s.Nonempty ∧ (s.eraseNone = ∅ ∨ s.eraseNone ∈ K)}
  isRelLowerSet_faces := by
    refine fun s hs => ⟨hs.1, fun t hts ht => ⟨ht, ?_⟩⟩
    have h := Finset.eraseNone.monotone hts
    rcases t.eraseNone.eq_empty_or_nonempty with h0 | h0
    · exact Or.inl h0
    · rcases hs.2 with h1 | h1
      · exact Or.inl (Finset.subset_empty.1 (h.trans h1.subset))
      · exact Or.inr ((K.isRelLowerSet_faces h1).2 h h0)

/-- The simplicial complex `K` with its subcomplex `L` **coned off**: one new vertex `none` is
added, and the cone over `L` with this apex is attached to `K`.  If `L` is the triangulated boundary
of a polygon or of a ball and `K` has no other simplices, this is a triangulation of the polygon or
the ball.  If `K` is a triangulated 3-manifold and `L` a component of its boundary, this component
is coned to a point.

See more: coward-lackenby-upper-bound p.12
See more: rst-traversing-three-manifold p.3
Convention: one subcomplex is coned off at a time; for several boundary components with a cone point each the construction is repeated. L may be any complex, its simplices being added to those of K; the sources have the case of a subcomplex. -/
def coneOff [DecidableEq V] (K L : PreAbstractSimplicialComplex V) :
    PreAbstractSimplicialComplex (Option V) :=
  K.map some ⊔ complexCone L

end Published3
