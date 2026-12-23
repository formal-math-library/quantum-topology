import Canon.Published2.Pseudomanifold.Basic
import Canon.Published2.ReducedEuler
import Canon.Published2.SimplicialComplex.Generated
import Canon.SimplicialComplex.SingularManifold

/-!
# Stars of interior vertices

The tetrahedra at an interior vertex of a triangulated three-manifold close up around the vertex.

## Main definitions

* `Published2.Pseudomanifold.IsInteriorStar T u`: the tetrahedra in `T` are those around an interior
  vertex `u`.
-/

namespace Published2.Pseudomanifold

/-- A finite set `T` of tetrahedra with the common vertex `u` is the *star of an interior vertex* if
the link of `u` is a sphere: every triangle with the vertex `u` of one of them lies in exactly two of
them, the tetrahedra with the vertex `w` are strongly connected, for `w = u` and for every other
vertex `w` of them, that is, any two are joined by a path of such tetrahedra in which consecutive
ones share a triangle, and the link has the Euler characteristic two.  The first two properties say
that the link is a connected closed surface.

See more: standard textbooks
Convention: a tetrahedron is its set of four vertices; by the classification of surfaces, the sphere is the connected closed surface of Euler characteristic two. -/
structure IsInteriorStar {V : Type*} [DecidableEq V] (T : Finset (Finset V)) (u : V) : Prop where
  /-- The members are tetrahedra with the vertex `u`. -/
  mem : ∀ t ∈ T, u ∈ t ∧ t.card = 4
  /-- A triangle with the vertex `u` lies in two tetrahedra. -/
  ncard_eq_two : ∀ t ∈ T, ∀ s ⊆ t, u ∈ s → s.card = 3 → {r : Finset V | r ∈ T ∧ s ⊆ r}.ncard = 2
  /-- The tetrahedra at a vertex are connected. -/
  isStronglyConnected : ∀ t ∈ T, ∀ w ∈ t,
    IsStronglyConnected (SimplicialComplex.generatedBy {r | r ∈ T ∧ w ∈ r}) 3
  /-- The link of `u` has the reduced Euler characteristic one. -/
  reducedEulerChar_link :
    reducedEulerChar ((SimplicialComplex.generatedBy (T : Set (Finset V))).link {u}) = 1

end Published2.Pseudomanifold
