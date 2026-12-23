/-
Closed bicollars of a subset of a space.
-/
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Basic

/-!
# Closed bicollars

A properly embedded two-sided surface `S` in a 3-manifold `M` has a product neighbourhood
`S × [-1, 1]`, with `S` as its middle level, that meets the boundary of `M` in `∂S × [-1, 1]`.

## Main definition

* `Published2.Bicollars.IsClosedBicollar B S c`: the map `c` is a closed bicollar of `S` relative to
  the subset `B`, such as the boundary of `M`.
-/

open Set Topology

namespace Published2.Bicollars

/-- The map `c : S × [-1, 1] → X` is a **closed bicollar** of the subset `S` of the space `X`
**relative to** the subset `B`, for instance of a properly embedded surface in a manifold relative
to the boundary of the manifold: it is a homeomorphism onto a closed subset of `X`, the part between
the outer levels `-1` and `1` has an open image, the middle level `0` is `S` itself, and a point of
the bicollar lies in `B` exactly if it lies over a point of `B`.

See more: hara-kitayama-character-varieties-splittings p.10
Convention: `∂S` is read as the part of `S` in `B`; for `B = ∅` the last condition is empty; `S` is then closed in `X`. -/
structure IsClosedBicollar {X : Type*} [TopologicalSpace X] (B S : Set X)
    (c : S × Icc (-1 : ℝ) 1 → X) : Prop where
  isClosedEmbedding : IsClosedEmbedding c
  isOpen_image : IsOpen (c '' {p | |(p.2 : ℝ)| < 1})
  apply_zero : ∀ x (t : Icc (-1 : ℝ) 1), (t : ℝ) = 0 → c (x, t) = x
  mem_iff : ∀ x t, c (x, t) ∈ B ↔ (x : X) ∈ B

end Published2.Bicollars
