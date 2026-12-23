import Mathlib.Analysis.Convex.SimplicialComplex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-!
# General position of simplicial complexes

Two simplices of dimensions `p` and `q` in a space of dimension `n` are in general position when
they meet in a set of dimension at most `p + q - n`, and not at all if this number is negative. Two
simplicial complexes are in general position when this holds for all their simplices.

## Main definitions

* `Published2.GeneralPosition.OfSimplices s t`: general position of two simplices.
* `Published2.GeneralPosition.OfComplexes K L`: general position of two simplicial complexes.
-/

namespace Published2.GeneralPosition

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The simplices with the vertices `s` and `t` are in **general position** in the space `E`: if
they meet, the dimension of their intersection is at most `dim s + dim t - dim E`.

See more: standard textbooks
Convention: a simplex is given by its vertices, one more than its dimension; the dimension of a convex set is that of its affine hull. -/
def OfSimplices [FiniteDimensional ℝ E] (s t : Finset E) : Prop :=
  (convexHull ℝ (s : Set E) ∩ convexHull ℝ (t : Set E)).Nonempty →
    Module.finrank ℝ (vectorSpan ℝ (convexHull ℝ (s : Set E) ∩ convexHull ℝ (t : Set E))) +
      Module.finrank ℝ E + 2 ≤ s.card + t.card

/-- The simplicial complexes `K` and `L` in the space `E` are in **general position**: every simplex
of `K` is in general position with every simplex of `L`.

See more: standard textbooks -/
def OfComplexes [FiniteDimensional ℝ E] (K L : Geometry.SimplicialComplex ℝ E) : Prop :=
  ∀ s ∈ K.faces, ∀ t ∈ L.faces, OfSimplices s t

end Published2.GeneralPosition
