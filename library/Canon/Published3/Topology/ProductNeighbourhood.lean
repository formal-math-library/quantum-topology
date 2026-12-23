/-
Product neighbourhoods of properly embedded two-sided submanifolds.
-/
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Maps.Basic

/-!
# Product neighbourhoods

A properly embedded surface with two sides in a 3-manifold has a neighbourhood that is the product
of the surface with a line, and this neighbourhood meets the boundary of the 3-manifold in the
product of the boundary of the surface with the line.  For a disc it is a thickened disc, whose rim
is an annulus in the boundary.  In the same way a simple closed curve with two sides in a surface
has an annulus as a neighbourhood.

## Main definition

* `Published3.IsProductNeighbourhood B C i c`: the map `c : F × ℝ → M` is a product neighbourhood of
  `i : F → M`, where `F` and `M` have the boundaries `B` and `C`.
-/

open Set Topology

namespace Published3

/-- The map `c : F × ℝ → M` is a **product neighbourhood**, or bicollar, of the submanifold `F` of
the manifold `M`, in the source a surface in a 3-manifold.  Here `F` has the boundary `B` and is
placed in `M` by the map `i`, and `M` has the boundary `C`.  The map `c` is a homeomorphism from
`F × ℝ` onto an open subset of `M`, with `c (x, 0) = i x`, and the points of `F × ℝ` that it sends
to the boundary of `M` are those of `B × ℝ`.

See more: hara-kitayama-character-varieties-splittings p.10
Convention: the interval `[-1, 1]` of the source is the line, and the neighbourhood is open; the boundaries are given as subsets, and both may be empty; `F` and `M` may be any spaces, for instance a circle and a surface. -/
structure IsProductNeighbourhood {F M : Type*} [TopologicalSpace F] [TopologicalSpace M] (B : Set F)
    (C : Set M) (i : F → M) (c : F × ℝ → M) : Prop where
  /-- The product is an open subset. -/
  isOpenEmbedding : IsOpenEmbedding c
  /-- The level zero is the submanifold. -/
  apply_zero : ∀ x, c (x, 0) = i x
  /-- The part on the boundary is that over the boundary of the submanifold. -/
  preimage_eq : c ⁻¹' C = B ×ˢ univ

end Published3
