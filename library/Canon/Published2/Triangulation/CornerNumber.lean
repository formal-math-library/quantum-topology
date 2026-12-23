/-
The corner numbers of integer weights on the edges of an ideal triangulation.
-/
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Rat.Cast.Defs
import Mathlib.Algebra.Field.Rat

/-!
# Corner numbers

Let triangles indexed by `F` have their sides labelled by edges in `E` through
`side : F → Fin 3 → E`, as for the faces of an ideal triangulation. A corner is a triangle with two
of its three sides. Integer weights on the edges, such as the numbers of points in which a curve
meets the edges, have a corner number at every corner: half of the sum of the weights of the two
sides of the corner minus the weight of the third side. For a curve in normal position the corner
number counts the arcs of the curve that cut off the corner.

## Main definitions

* `Published2.Triangulation.cornerNumber side k f i`: the corner number of the weights `k` at the
  corner of the triangle `f` between its sides `i` and `i + 1`.
-/

namespace Published2

namespace Triangulation

variable {F E : Type*}

/-- The *corner number* of the integer weights `k : E → ℤ` on the edges, for a labelling
`side : F → Fin 3 → E` of the sides of triangles by edges, at the corner of the triangle `f` between
its sides `i` and `i + 1`: the rational number `(k a + k b - k c) / 2`, where `a` and `b` are the
edges of these two sides and `c` is the edge of the remaining side `i + 2` (addition in `Fin 3` is
cyclic).

For the edge coordinates `k` of a simple diagram this is its corner coordinate at the corner.

See more: standard; fkl-unicity p.17
Convention: the corner between the sides `i` and `i + 1` of the triangle `f` is given by the pair `(f, i)`; the weights may be any integers, where the source has the edge coordinates of a simple diagram, and the value is a rational number, an integer when the three weights have an even sum. -/
def cornerNumber (side : F → Fin 3 → E) (k : E → ℤ) (f : F) (i : Fin 3) : ℚ :=
  ((k (side f i) + k (side f (i + 1)) - k (side f (i + 2)) : ℤ) : ℚ) / 2

end Triangulation

end Published2
