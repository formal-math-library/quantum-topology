/-
Permutohedra.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Real.Basic

/-!
# Permutohedra

The permutohedron of dimension `n - 1` lies in `ℝ^n`: it is the convex hull of the points whose
coordinates are the numbers `1, …, n` in some order. Its half-spaces are known, one for every set
`T` of coordinates: the coordinates in `T` add up to at least `1 + ⋯ + |T|`. This file takes the
half-spaces as the definition, and lets the coordinates of the permutohedron be any finite set of
the coordinates of the space around it, so that the facets of a permutohedron are made of
permutohedra in the same space.

* `StatementNotions.permutohedron S`: the permutohedron on the coordinates in `S`.
-/

open Finset

namespace StatementNotions

variable {ι : Type*}

/-- The **permutohedron** on a finite set `S` of coordinates of `ℝ^ι`: the points `x` whose
coordinates outside `S` are zero, whose coordinates in `S` add up to `1 + 2 + ⋯ + |S|`, and for
which the coordinates in every subset `T` of `S` add up to at least `1 + 2 + ⋯ + |T|`.

Convention: the source has the permutohedron on all the coordinates of `ℝ^n`, with `n ≥ 1`; a set `S` of coordinates is allowed here, and the permutohedron on the empty set is the origin.

See more: lawson-lipshitz-sarkar-burnside p.12 -/
def permutohedron (S : Finset ι) : Set (ι → ℝ) :=
  {x | (∀ i ∉ S, x i = 0) ∧ ∑ i ∈ S, x i = S.card * (S.card + 1) / 2 ∧
    ∀ T ⊆ S, (T.card * (T.card + 1) / 2 : ℝ) ≤ ∑ i ∈ T, x i}

end StatementNotions
