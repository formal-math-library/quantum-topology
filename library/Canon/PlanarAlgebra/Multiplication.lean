/-
The multiplication tangle, after V. F. R. Jones, Planar algebras I, introduction.
-/
import Canon.PlanarAlgebra.Operations

/-!
# The multiplication tangle

The multiplication tangle `M_k` of the planar operad has an outer disc with `k` marked points
above and `k` below, and two internal discs of the same kind, `D1` above `D2`.  Its strings are
vertical: they join the upper points of `D1` to the upper points of the outer disc, the lower
points of `D1` to the upper points of `D2`, and the lower points of `D2` to the lower points of
the outer disc.  In a planar algebra, putting `x` into `D1` and `y` into `D2` gives the product
`x y`.

The discs of the operad are the boxes of the first section of the source.  Accordingly a tangle
with internal discs is here a tangle of `PlanarAlgebraB.TangleB` whose boxes carry the names of
the discs as labels.

## Main definitions

* `PlanarAlgebraB.MultiplicationDisc`: the names of the two internal discs, `upper` for `D1` and
  `lower` for `D2`.
* `PlanarAlgebraB.TangleB.multiplication`: the multiplication tangle `M_k`.
-/

namespace PlanarAlgebraB

/-- The names of the internal discs of the multiplication tangle of colour `k`, as labels of
boxes: a box with `k` marked points above and `k` below has two possible names, the numbers `0`
and `1`, and a box of another size has none. -/
abbrev MultiplicationDisc (k j : ℕ) : Type :=
  { _i : Fin 2 // j = k }

/-- The name of the internal disc `D1` of the multiplication tangle. -/
def MultiplicationDisc.upper {k : ℕ} : MultiplicationDisc k k :=
  ⟨0, rfl⟩

/-- The name of the internal disc `D2` of the multiplication tangle. -/
def MultiplicationDisc.lower {k : ℕ} : MultiplicationDisc k k :=
  ⟨1, rfl⟩

/-- The multiplication tangle `M_k`, up to isotopy: the tangle with `k` end points on its top
edge and `k` on its bottom edge that has two internal discs, `D1` above `D2`, each with `k`
marked points above and `k` below, and `3 k` vertical strings and no closed string.  The strings
join the upper points of `D1` to the top edge, the lower points of `D1` to the upper points of
`D2`, and the lower points of `D2` to the bottom edge, in the order from left to right.  The
region on the left of the strings is unshaded, and it is the marked region of all three discs.

See more: jones-planar-algebras-i p.6
See more: jones-planar-algebras-i p.7
See more: jones-planar-algebras-i p.6
Convention: a tangle with internal discs is a tangle of `TangleB` whose boxes are labelled by the names of the discs, `upper` for D1 and `lower` for D2; the marked region of a disc is the one on its left, unshaded; tangles are taken up to isotopy, so that for k = 0 the two discs have no relative position. -/
def TangleB.multiplication (k : ℕ) : TangleB (MultiplicationDisc k) false k k :=
  TangleB.box MultiplicationDisc.upper * TangleB.box MultiplicationDisc.lower

end PlanarAlgebraB
