/-
Sets of unit cubes that are not pinched along an edge.
-/
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Notation.Pi.Basic
import Mathlib.Data.Set.Defs

/-!
# Sets of cubes without edge pinches

A finite union of unit cubes of the tiling of space is a solid whose boundary need not be a surface.
One reason is that two cubes touch along an edge only, so that the solid is pinched there.

## Main definitions

* `Published2.Cubical.HasNoEdgePinch C`: the set `C` of cubes is not pinched along an edge.
-/

namespace Published2.Cubical

/-- A set of unit cubes of the tiling of `ℝ^3`, given by the set `C` of their lowest vertices, is
**not pinched along an edge**: if two cubes of the set meet in an edge only, then one of the two
other cubes at that edge belongs to the set.  The four cubes at an edge are those at `c`, `c + e`,
`c + f` and `c + e + f`, where `e` and `f` are the unit vectors of two different directions.

See more: standard textbooks
Convention: the dimension of the space is arbitrary; an edge of three-dimensional space becomes a face of codimension two. -/
def HasNoEdgePinch {ι : Type*} [DecidableEq ι] (C : Set (ι → ℤ)) : Prop :=
  ∀ (c : ι → ℤ) (i j : ι), i ≠ j →
    (c ∈ C → c + Pi.single i 1 + Pi.single j 1 ∈ C →
      c + Pi.single i 1 ∈ C ∨ c + Pi.single j 1 ∈ C) ∧
    (c + Pi.single i 1 ∈ C → c + Pi.single j 1 ∈ C →
      c ∈ C ∨ c + Pi.single i 1 + Pi.single j 1 ∈ C)

end Published2.Cubical
