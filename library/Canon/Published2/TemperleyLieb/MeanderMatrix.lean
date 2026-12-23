/-
The meander matrix: the Gram matrix of the crossingless matchings of points on a line.
-/
import Canon.Published2.PlanarDiagram
import Mathlib.LinearAlgebra.Matrix.Defs

/-!
# The meander matrix

* `Published2.TemperleyLieb.meanderMatrix δ n`: the matrix whose entry at two crossingless matchings
  of `n` points is the loop value `δ` to the number of circles that they form together.
-/

namespace Published2.TemperleyLieb

open TemperleyLiebB

/-- The **meander matrix** with loop value `δ`: the Gram matrix of the crossingless matchings of `n`
points on a line. Two matchings, the one drawn above the line and the mirror image of the other
drawn below it, form a number of circles, and the entry is `δ` to the power of this number.

See more: standard notion (Di Francesco, Golinelli and Guitter, Meanders and the Temperley–Lieb algebra)
Convention: the matchings are the Temperley–Lieb diagrams with no point on the bottom edge; for odd `n` there is none, and the matrix is empty. -/
def meanderMatrix {k : Type*} [CommRing k] (δ : k) (n : ℕ) :
    Matrix (Diagram 0 n) (Diagram 0 n) k :=
  Matrix.of fun a b => δ ^ PlanarDiagram.meanderCircles a b

end Published2.TemperleyLieb
