/-
The double of a space along a subset.
-/
import Mathlib.Topology.Maps.Basic

/-!
# The double of a space along a subset

## Main definition

* `Published3.IsDoubleAlong A j₀ j₁`: the maps `j₀ j₁ : X → D` exhibit `D` as two copies of the
  space `X` glued along `A`.
-/

namespace Published3

open Set Topology

/-- The maps `j₀ j₁ : X → D` exhibit the space `D` as the **double** of `X` along the subset `A`:
the space `D` is the union of two closed copies of `X`, which have exactly the points of `A` in
common.  So `D` is the quotient of two disjoint copies of `X` in which the two copies of each point
of `A` are identified.

For a manifold with boundary one takes the boundary as `A` and gets a manifold without boundary.

Original citation: Lee, Introduction to Topological Manifolds.
See more: standard notion (Friedl, Algebraic topology I - VI, Section 44.5; Purcell, Hyperbolic Knot Theory,
arXiv:2002.12652, Definition 13.18; Schwede, Global homotopy theory, arXiv:1802.09382)
Convention: `X` may be any topological space; `A` is then closed. -/
structure IsDoubleAlong {X D : Type*} [TopologicalSpace X] [TopologicalSpace D] (A : Set X)
    (j₀ j₁ : X → D) : Prop where
  isClosedEmbedding_left : IsClosedEmbedding j₀
  isClosedEmbedding_right : IsClosedEmbedding j₁
  range_union_range : range j₀ ∪ range j₁ = univ
  eq_iff : ∀ x y, j₀ x = j₁ y ↔ x = y ∧ x ∈ A

end Published3
