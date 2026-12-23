/-
The parts of a stated skein algebra of given state sum.
-/
import Canon.Export.Skein.EndStateSum
import Canon.Skein.StatedAlgebra

/-!
# The grading of a stated skein algebra by state sums

The states of a stated tangle are the signs at its ends.  For a boundary edge of the surface, or a
union `C` of boundary edges, the sum of the states of the ends over `C` is the degree of a grading
of the stated skein algebra.

## Main definitions

* `Published2.StatedSkein.stateSumSubmodule o R r C m`: the submodule spanned by the stated
  tangles whose states over `C` have the sum `m`.
-/

open scoped Manifold ContDiff

namespace Published2.StatedSkein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]

/-- The *part of degree `m`* of the stated skein algebra of the surface `S`, for the state sum over
the set `C`: the submodule spanned by the classes of the stated tangles whose ends over `C` have
states with the sum `m`.

See more: costantino-le-stated-skein p.16
Convention: C is any set of points of S, a boundary edge in the source; the parts are those of a grading when C is a union of boundary edges. -/
noncomputable def stateSumSubmodule (o : Manifold.Orientation I S) (R : Type*) [CommRing R]
    (r : Rˣ) (C : Set S) (m : ℤ) : Submodule R (Skein.StatedSkein o R r) :=
  Submodule.span R (Skein.StatedSkein.mk o R r '' {T | Export.endStateSum T C = m})

end Published2.StatedSkein
