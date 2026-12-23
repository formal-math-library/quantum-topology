/-
The tree dual to a two-sided hypersurface of a space.
-/
import Canon.Lemmas.Port.Topology.SurfaceTree.Pieces
import Mathlib.Combinatorics.SimpleGraph.Basic

/-!
# The dual tree of a hypersurface

A two-sided hypersurface `S` of a connected manifold `X`, for example an incompressible surface in a
3-manifold, lifts to a family of hypersurfaces in the universal covering of `X`.  Each of them
separates, so they are the edges of a tree, whose vertices are the components of the complement.
The fundamental group of `X` acts on this tree.

## Main definition

* `Published3.BassSerre.dualTree x₀ S`.
-/

namespace Published3.BassSerre

/-- The **dual tree** of a hypersurface `S` of the space `X`.  Its vertices are the components of
the complement of the preimage of `S` in the universal covering of `X`, and two of them are joined
by an edge if a path that meets the preimage of `S` only once leads from one to the other.

The universal covering is not named: with a base point `x₀` of `X`, its points are the homotopy
classes of paths from `x₀`, and a component of the complement is such a class of paths that end
outside `S`, up to continuation by paths outside `S`.

See more: standard notion (Morgan, Λ-trees and their applications, arXiv:math/9201265, §1, Example 4; after
Scott and Wall, 1979).
Convention: defined for every subset `S`; the graph is a tree when `S` is compact and two-sided and `X` has a universal covering. -/
def dualTree {X : Type*} [TopologicalSpace X] (x₀ : X) (S : Set X) :
    SimpleGraph (Port.Piece x₀ Sᶜ) :=
  .fromRel fun u v => ∃ (a b : X) (ha : a ∈ Sᶜ) (hb : b ∈ Sᶜ) (p : Path.Homotopic.Quotient x₀ a)
    (γ : Path a b), (∃! t, γ t ∈ S) ∧ .of ha p = u ∧ .of hb (p.trans (.mk γ)) = v

end Published3.BassSerre
