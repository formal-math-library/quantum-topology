/-
The gradings of the nonzero classes of Lee homology.
-/
import Canon.Khovanov.Rasmussen

/-!
# The gradings of Lee homology

The `q`-grading of Lee's complex of an oriented link diagram induces a filtration of Lee homology,
which gives each nonzero class `x` a grading `s(x)`.  Rasmussen's numbers `s_min` and `s_max` are
the least and the greatest of these integers.

## Main definition

* `Published2.LeeHomology.gradings D o`: the gradings of the nonzero classes of the Lee homology of
  the oriented link diagram `(D, o)`.
-/

namespace Published2.LeeHomology

open Diagram KhovanovB

/-- The **gradings of the nonzero classes** of the Lee homology `Kh′(D)` of the oriented link
diagram `(D, o)`: the set of the integers `s(x)` for `x ≠ 0` in `Kh′(D)`, where `s` is the grading
that the `q`-grading of Lee's complex induces on its homology.

See more: rasmussen-slice-genus p.6 -/
def gradings (D : PD) (o : D.Orientation) : Set ℤ :=
  {i | ∃ x : KhovanovB.LeeHomology D, x ≠ 0 ∧ FilteredComplex.HasGrading (leeFiltration D o) x i}

end Published2.LeeHomology
