import Canon.Tangle.EvenTangle

/-!
# Unoriented tangles with standard end points

`TangleB.IsTangleOfType m n T` says that the tangle `T`, whose `n + m` arcs are counted in its
type, is an unoriented `(m, n)`-tangle: a tangle between the planes `z = 0` and `z = 1` whose arcs
end at the first `2 n` integer points of the bottom line and the first `2 m` integer points of the
top line, and are perpendicular to the two planes near their ends.
-/

namespace TangleB

/-- The tangle `T`, with `n + m` arcs and any number of closed components, is an unoriented
`(m, n)`-tangle: its box has height `1`, so that it lies between the planes `z = 0` and `z = 1`;
the end points of its arcs are exactly the `2 n` points `(1, 0, 0), …, (2 n, 0, 0)` of the bottom
plane and the `2 m` points `(1, 0, 1), …, (2 m, 0, 1)` of the top plane; and near each of its two
end points every arc is perpendicular to the plane in which that end point lies.  The tangle is
given with a parametrisation, and the condition depends only on its image.

Convention: the first index `m` counts the pairs of end points in the top plane `z = 1` and the second index `n` the pairs in the bottom plane `z = 0`; the space between the two planes is read as a box of height 1, of any width, with `y` between -1 and 1.

See more: khovanov-functor-valued-tangles p.27
See more: khovanov-functor-valued-tangles p.27 -/
def IsTangleOfType (m n : ℕ) {c : ℕ} (T : TangleB (n + m) c) : Prop :=
  T.IsEvenTangle m n

end TangleB
