/-
The exponent of the sign of an edge of the cube of smoothings.
-/
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Defs
import Mathlib.Order.Defs.LinearOrder

/-!
# The signs of the edges of the cube

An edge of the cube `{0, 1}ⁿ` changes one coordinate `j` from `0` to `1`. In the Khovanov complex of
a diagram with `n` numbered crossings its map gets the sign `-1` to the number of coordinates before
`j` that are `1`, the crossings before `j` with the 1-smoothing.

## Main definition

* `Published3.Khovanov.edgeSignExponent ξ j`: this number.
-/

namespace Published3.Khovanov

/-- The exponent `∑_{i < j} ξᵢ` of the sign `(-1)^ξ` on the edge of the cube that starts at the
vertex `ξ` and changes the coordinate `j`: the number of coordinates `i < j` with `ξᵢ = 1`.  For the
cube of smoothings of a link diagram it counts the crossings before `j` that carry the 1-smoothing.

See more: bar-natan-khovanov-2002 p.7
Convention: the coordinates are indexed by any finite linearly ordered set; the value `true` is `1`; the coordinate `ξⱼ` itself, the star of the source, does not matter. -/
def edgeSignExponent {X : Type*} [Fintype X] [LinearOrder X] (ξ : X → Bool) (j : X) : ℕ :=
  (Finset.univ.filter fun i => i < j ∧ ξ i = true).card

end Published3.Khovanov
