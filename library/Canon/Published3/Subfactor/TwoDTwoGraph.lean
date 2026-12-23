/-
The principal graphs of the 2D2 subfactor.
-/
import Canon.PrincipalGraph.Pointed
import Mathlib.Data.Finset.Sym

/-!
# The principal graphs of the 2D2 subfactor

## Main definitions

* `Published3.Subfactor.twoDTwoGraph`, `Published3.Subfactor.twoDTwoDualGraph`: the two principal
  graphs of the subfactor named 2D2, of index `3 + √5`.
-/

namespace Published3.Subfactor

/-- The first of the two **principal graphs of the 2D2 subfactor**, with ten vertices. They are
numbered by their distance from the base `0`: one at each of the distances `0`, `1`, `2`, then
`3, 4` at distance three, `5, 6, 7, 8` at distance four, and `9` at distance five, joined to `6` and
`7`.

See more: amp-classification-subfactors-index p.73 -/
def twoDTwoGraph : PointedGraph (Fin 10) where
  adj v w := if s(v, w) ∈ ({s(0, 1), s(1, 2), s(2, 3), s(2, 4), s(3, 5), s(3, 6), s(4, 7), s(4, 8),
    s(6, 9), s(7, 9)} : Finset (Sym2 (Fin 10))) then 1 else 0
  adj_comm v w := by rw [Sym2.eq_swap (a := v)]
  base := 0

/-- The second of the two **principal graphs of the 2D2 subfactor**, with eight vertices: a diamond,
the square with the corners `2, 3, 5, 4`, and two arms of length two at opposite corners, from the
base `0` to `2` and from `5` to `7`.

See more: amp-classification-subfactors-index p.73 -/
def twoDTwoDualGraph : PointedGraph (Fin 8) where
  adj v w := if s(v, w) ∈ ({s(0, 1), s(1, 2), s(2, 3), s(2, 4), s(3, 5), s(4, 5), s(5, 6),
    s(6, 7)} : Finset (Sym2 (Fin 8))) then 1 else 0
  adj_comm v w := by rw [Sym2.eq_swap (a := v)]
  base := 0

end Published3.Subfactor
