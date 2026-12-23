/-
The positive Hopf link in Euclidean 3-space.
-/
import Canon.Knot.Standard

/-!
# The positive Hopf link

With its two circles oriented there are two Hopf links up to isotopy: the linking number of the
circles is `1` for one of them and `-1` for the other.  The link `Knot.hopfLink` of the library is
the second; here is the first.

## Main definitions

* `Published3.positiveHopfLink`: the positive, or right-handed, Hopf link.
-/

open scoped Manifold

namespace Published3

/-- The *positive Hopf link*, also called right-handed: the two linked unit circles
`t ↦ (cos t, sin t, 0)` and `t ↦ (1 + cos t, 0, -sin t)` of `ℝ³`.  These are the circles of the
Hopf link `Knot.hopfLink`, the second one with the opposite direction, so that the linking number
of the two is `1`.

See more: budney-jsj-knot-complements p.8
Convention: the source's link of two circles lies in the 3-sphere and its right-handed form has positive linking number; here it is given in `ℝ³`, by two round circles. -/
noncomputable def positiveHopfLink :
    Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 2 :=
  Knot.hopfLink.reorient ![false, true]

end Published3
