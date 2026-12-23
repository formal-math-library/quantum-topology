/-
Systems of disjoint, properly embedded discs in a 3-manifold.
-/
import Canon.Manifold3.EssentialDisc

/-!
# Systems of discs

Haken manifolds, handlebodies and normal surfaces are cut up along discs: disjoint discs of a
3-manifold with boundary, each of which meets the boundary exactly in its boundary circle.  To cut
along a disc `D` one takes a product neighbourhood `D × ℝ` of it.

## Main definition

* `Published2.DiscSystem.IsDiscSystem A`: the components of `A` form a locally finite family of
  properly embedded discs with product neighbourhoods.
-/

open Set Topology

namespace Published2.DiscSystem

/-- The subset `A` of the 3-manifold `X` with boundary is a **system of disjoint, properly embedded
discs**.  The discs are the connected components `D` of `A`.  Each of them is properly embedded, so
it meets the boundary of `X` exactly in its boundary circle, and it is tame: it has a product
neighbourhood, an open set of `X` that is homeomorphic to `D × ℝ` with `D` as the level `0`.  Only
finitely many of the discs come near a given point of `X`.  So `A` is a closed surface along which
`X` can be cut, and in a compact `X` there are finitely many discs.

See more: standard textbooks
Convention: topological category; there may be no disc, or in a non-compact `X` infinitely many, not accumulating; discs may be parallel to each other or to the boundary; `X` may be any space, which is a 3-manifold near the discs. -/
structure IsDiscSystem {X : Type*} [TopologicalSpace X] (A : Set X) : Prop where
  /-- The components are properly embedded discs. -/
  isProperDisc : ∀ x ∈ A, Manifold3.IsProperDisc (connectedComponentIn A x)
  /-- Each of them has a product neighbourhood. -/
  exists_neighbourhood : ∀ x ∈ A, ∃ h : connectedComponentIn A x × ℝ → X,
    IsOpenEmbedding h ∧ ∀ y, h (y, 0) = y
  /-- They form a locally finite family. -/
  locallyFinite : LocallyFinite fun D : connectedComponentIn A '' A => (D : Set X)

end Published2.DiscSystem
