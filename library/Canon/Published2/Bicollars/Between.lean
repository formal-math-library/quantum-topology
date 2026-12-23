/-
Bicollars of the common boundary of two pieces of a space.
-/
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Bicollars between two pieces

Let a space be cut along a two-sided surface into two pieces, which meet exactly in the surface.  A
bicollar of the surface is a product neighbourhood whose levels below zero lie in the first piece
and whose levels above zero lie in the second.

Every subset `Q` comes with a second piece, the closure of its complement.  The two meet in the rim
of `Q`, the points of `Q` that are not interior.

## Main definition

* `Published2.Bicollars.IsBicollarBetween P Q c`: the map `c` is a bicollar of `P ∩ Q` with `P`
  below and `Q` above.
-/

open Topology

namespace Published2.Bicollars

/-- Let `P` and `Q` be subsets of a space `X`, for instance two pieces of a manifold with a common
boundary surface `P ∩ Q`.  The map `c` from `(P ∩ Q) × ℝ` to `X` is a **bicollar** of `P ∩ Q`
**between `P` and `Q`**: it is an open embedding and the identity on the level zero, the levels up
to zero lie in `P`, and the levels from zero on lie in `Q`.

See more: klug-arf-proper-link p.7
Convention: topological: any subsets `P` and `Q` of any space, and `c` is an embedding of spaces, where the source has smooth manifolds and a smooth embedding; the levels are all real numbers, where the source has those between `-1` and `1`. -/
structure IsBicollarBetween {X : Type*} [TopologicalSpace X] (P Q : Set X)
    (c : ↥(P ∩ Q) × ℝ → X) : Prop where
  isOpenEmbedding : IsOpenEmbedding c
  apply_zero : ∀ x, c (x, 0) = x
  mem_left : ∀ x t, t ≤ 0 → c (x, t) ∈ P
  mem_right : ∀ x t, 0 ≤ t → c (x, t) ∈ Q

end Published2.Bicollars
