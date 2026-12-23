/-
String links, after Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev knot invariants, §1.7.3.

Main declaration: `TangleB.IsStringLink`.
-/
import Canon.Tangle.Basic

namespace TangleB

/-- `T.IsStringLink p` says that the tangle `T`, with `n` arcs and no closed components, is a
string link on `n` strings over the points `p 0, …, p (n - 1)`: its box has unit width, and its
`i`-th arc runs from the point `(p i, 0, height)` of the top face to the point `(p i, 0, 0)` of
the bottom face vertically below it.

As the end points of a tangle are distinct points of the open top and bottom edges in the plane
`y = 0`, the numbers `p i` are then distinct and lie strictly between `0` and `1`. The case
`n = 1` is a long knot, and `n = 0` is the empty string link.

See more: cdm-vassiliev-book p.29
Convention: the strings of a string link are parametrised from the top face to the bottom face; the book's unoriented string link is the image of the tangle, which has exactly one such orientation.
-/
def IsStringLink {n : ℕ} (p : Fin n → ℝ) (T : TangleB n 0) : Prop :=
  T.width = 1 ∧ ∀ i : Fin n, T.arc i 0 = (p i, 0, T.height) ∧ T.arc i 1 = (p i, 0, 0)

end TangleB
