/-
Boundary patterns of 3-manifolds and the homeomorphisms that respect them.
-/
import Canon.FockGoncharov.MarkedTrivalentGraph
import Canon.Surface.Curve
import Canon.TopManifold.Basic
import Canon.TopManifold.Boundary

/-!
# 3-manifolds with boundary patterns

A boundary pattern of a 3-manifold is a system of curves and trivalent graphs in its boundary.  It
keeps track of the places where the manifold was cut off a larger one, or where something is to be
glued to it.  Two manifolds with boundary patterns are the same when a homeomorphism takes one
pattern to the other.

## Main definitions

* `Published3.IsBoundaryPattern P`: the subset `P` is a boundary pattern of the 3-manifold.
* `Published3.PatternHomeomorphic P Q`: some homeomorphism takes the boundary pattern `P` to the
  boundary pattern `Q`.
-/

open TopManifold FockGoncharov.IsMarkedTrivalentGraph

namespace Published3

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]

/-- The subset `G` is a **trivalent graph**: it consists of finitely many vertices and of edges
between them, and three edge ends meet at every vertex.  An edge may be a loop, with two ends at
its vertex, and two edges may have the same ends. -/
def IsTrivalentGraph (G : Set M) : Prop :=
  ∃ (V : Finset M) (n : ℕ) (edge : Fin n → C(unitInterval, M)),
    IsGraphOn V edge ∧ (∀ v ∈ V, valence edge v = 3) ∧ G = support V edge

/-- The subset `P` of the 3-manifold `M` is a **boundary pattern**: it lies in the boundary of `M`
and consists of finitely many disjoint pieces, each a simple closed curve or a trivalent graph.

See more: lackenby-algorithms-3-manifold-theory p.28 -/
def IsBoundaryPattern (P : Set M) : Prop :=
  IsTopologicalManifold 3 M ∧ P ⊆ boundary 3 M ∧ ∃ (n : ℕ) (c : Fin n → Set M),
    (∀ i, Surface.IsSimpleClosedCurve (c i) ∨ IsTrivalentGraph (c i)) ∧
      (Pairwise fun i j => Disjoint (c i) (c j)) ∧ P = ⋃ i, c i

/-- The 3-manifolds `M` and `N` with the boundary patterns `P` and `Q` are **homeomorphic**: there
is a homeomorphism from `M` onto `N` that takes `P` to `Q`.

See more: lackenby-algorithms-3-manifold-theory p.28 -/
def PatternHomeomorphic (P : {P : Set M // IsBoundaryPattern P})
    (Q : {Q : Set N // IsBoundaryPattern Q}) : Prop :=
  ∃ h : M ≃ₜ N, h '' P = Q

end Published3
