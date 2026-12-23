/-
The diagrams of a given tangle, with and without orientation.
-/
import Canon.Tangle.Presents

/-!
# The diagrams of a tangle

A tangle in generic position has a plane diagram, its projection with the branch in front marked
at every crossing, and `TangleB.PD.Presents` says which codes are read off it.  A tangle is taken
up to isotopy, so a diagram of a tangle `T` is a plane diagram of any tangle isotopic to `T`.

## Main definitions

* `Published3.IsDiagramOfTangle P o T`: the oriented code `(P, o)` is a diagram of the oriented
  tangle `T`.
* `Published3.IsDiagramOfUnorientedTangle P T`: the code `P` is a diagram of the unoriented tangle
  that underlies `T`.
-/

namespace Published3

variable {a b k l : ℕ}

/-- The oriented code `(P, o)` is a **diagram of the oriented tangle** `T`, or represents it: it is
the code of the plane diagram of some tangle isotopic to `T`.

See more: khovanov-functor-valued-tangles p.27
See more: khovanov-functor-valued-tangles p.28 -/
def IsDiagramOfTangle (P : TangleB.PD a b) (o : P.Orientation) (T : TangleB k l) : Prop :=
  ∃ T' : TangleB k l, T'.IsotopicB T ∧ P.Presents o T'

/-- The code `P` is a **diagram of the unoriented tangle** that underlies `T`: its strands and the
components of the tangle can be directed in such a way that `P` is a diagram of the oriented
tangle.  A tangle in the same box with the same image as `T` is `T` with other directions, and
another parametrisation, of its components.

See more: khovanov-functor-valued-tangles p.27
See more: khovanov-functor-valued-tangles p.29 -/
def IsDiagramOfUnorientedTangle (P : TangleB.PD a b) (T : TangleB k l) : Prop :=
  ∃ (T' : TangleB k l) (o : P.Orientation),
    T'.width = T.width ∧ T'.height = T.height ∧ T'.carrier = T.carrier ∧ IsDiagramOfTangle P o T'

end Published3
