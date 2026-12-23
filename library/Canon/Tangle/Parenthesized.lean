/-
Parenthesized tangles, after Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev knot invariants,
§10.3.5, for the tangles in a box of `Canon.Tangle.Basic`.

Main declaration: `ParenthesizedTangleB`.
-/
import Canon.Tangle.Reparam
import Canon.Topology.Knot.Kontsevich.Word
import Mathlib.Data.Set.Card

/-- A parenthesized tangle `(T, u, v)` with `a` interval components and `c` closed components: an
oriented tangle `T` in a box, and two monomials `u` and `v`, non-associative and in a single
variable, whose degrees are the numbers of boundary points of `T` on the top face of the box, for
`u`, and on its bottom face, for `v`. Each monomial is read as a way of putting parentheses
around the boundary points of its face.

The oriented tangle `T` is a parametrised tangle taken up to orientation-preserving changes of
parametrisation, a class of the relation `TangleB.IsReparam`. The boundary points of a tangle are
its only points on the top face `z = height` and on the bottom face `z = 0`, all its other points
being in the open box; so the two numbers are counted on the image of a parametrisation, and
they are the same for all parametrisations of `T`. A non-associative monomial in a variable `x`
is a bracketing of a product of `n` factors `x`, and `n` is its degree; the empty monomial, of
degree `0`, is the only one that a face without boundary points can carry.

See more: cdm-vassiliev-book p.304
See more: cdm-vassiliev-book p.28
See more: cdm-vassiliev-book p.304
Convention: an oriented tangle is a class of parametrised tangles of `TangleB` for `TangleB.IsReparam`, in a box with lower left corner at the origin, which fixes the translation; the monomials are the elements of the free magma on one generator and the empty monomial `1` of degree 0, for a face without points.
-/
structure ParenthesizedTangleB (a c : ℕ) where
  /-- The oriented tangle `T`: a parametrised tangle up to orientation-preserving changes of
  parametrisation. -/
  tangle : Quot (TangleB.IsReparam (a := a) (c := c))
  /-- The monomial `u`, a set of parentheses on the upper boundary points. -/
  upper : NonAssocWord Unit
  /-- The monomial `v`, a set of parentheses on the lower boundary points. -/
  lower : NonAssocWord Unit
  /-- The degree of `u` is the number of points of the tangle on the top face. -/
  degree_upper : ∀ T : TangleB a c, Quot.mk _ T = tangle →
    upper.length = Set.ncard {p | p ∈ T.carrier ∧ p.2.2 = T.height}
  /-- The degree of `v` is the number of points of the tangle on the bottom face. -/
  degree_lower : ∀ T : TangleB a c, Quot.mk _ T = tangle →
    lower.length = Set.ncard {p | p ∈ T.carrier ∧ p.2.2 = 0}
