/-
Averages of an element over the unitaries of a subalgebra.
-/
import Mathlib.Algebra.Star.Subalgebra
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Convex.Hull

/-!
# Averages over unitaries

Dixmier's averaging method looks for elements fixed by a group of unitaries among the convex
combinations of the conjugates `u b u*` of an element `b`, and their limits.

## Main definition

* `Published2.unitaryAverages N b`: the convex hull of the conjugates of `b` by the unitaries of
  `N`.
-/

namespace Published2

variable {B : Type*} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]

/-- The **averages** of an element `b` of a `*`-algebra over the unitaries of a `*`-subalgebra `N`:
the convex combinations, with real coefficients, of the conjugates `u b u*` of `b` by the unitary
elements `u` of `N`.  The element `b` need not lie in `N`.

See more: standard textbooks
Convention: only finite convex combinations are taken, no closure in a topology. -/
def unitaryAverages (N : StarSubalgebra ℂ B) (b : B) : Set B :=
  convexHull ℝ {x | ∃ u ∈ unitary B, u ∈ N ∧ x = u * b * star u}

end Published2
