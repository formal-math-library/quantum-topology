/-
Triangle moves of polygonal knots: an edge is pushed across a free triangle.
-/
import Mathlib.Analysis.Convex.Hull
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# Triangle moves of polygonal knots

Let a triangle with the corners `A`, `B`, `C` meet a polygonal knot exactly in its side from `A` to
`B`.  The triangle move, also called the `Δ`-move, replaces this side by the two other sides.  Two
polygonal knots are equivalent when a sequence of triangle moves and inverse triangle moves leads
from one to the other.

As in `Knot.IsPolygonal`, a polygonal knot is a subset of a real vector space.  For links that are
given by the lists of their vertices, the triangle moves and their inverses are the elementary moves
`Published3.PolygonalLink.IsElementaryMove`.

## Main definitions

* `Published.PolygonalKnot.IsFreeTriangle`: the triangle `A B C` meets a set exactly in its side
  from `A` to `B`.
* `Published.PolygonalKnot.pushEdge`: the edge from `A` to `B` is replaced by the edges from `A` to
  `C` and from `C` to `B`.
* `Published.PolygonalKnot.IsTriangleMove`: a triangle move.
-/

namespace Published.PolygonalKnot

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The triangle with the corners `A`, `B`, `C` is *free* on the edge from `A` to `B` of the set
`K`: its corners do not lie on a line, and it meets `K` exactly in its side from `A` to `B`.

Original citation: Burde, Zieschang, Knots.
See more: standard notion (Hass and Lagarias, The number of Reidemeister moves needed for unknotting,
arXiv:math/9807012, §2, moves (2) and (2'))
Convention: the triangle is the filled one, with its sides; the condition is stated for all subsets of a real vector space, the usual case being that of polygonal knots in 3-space. -/
def IsFreeTriangle (K : Set E) (A B C : E) : Prop :=
  ¬ Collinear ℝ {A, B, C} ∧ convexHull ℝ {A, B, C} ∩ K = segment ℝ A B

/-- The set `K` with its edge from `A` to `B` replaced by the edges from `A` to `C` and from `C`
to `B`. -/
def pushEdge (K : Set E) (A B C : E) : Set E :=
  K \ segment ℝ A B ∪ (segment ℝ A C ∪ segment ℝ C B)

/-- A **triangle move** from `K` to `K'`: some triangle with the corners `A`, `B`, `C` is free on
the edge from `A` to `B` of `K`, and `K'` is `K` with this edge replaced by the two other sides of
the triangle.

Original citation: Burde, Zieschang, Knots.
See more: standard notion (Hass and Lagarias, The number of Reidemeister moves needed for unknotting,
arXiv:math/9807012, §2, moves (2) and (2'))
See more: hass-lagarias-pippenger-complexity p.2
Convention: the relation is stated for all subsets of a real vector space; the usual case is that of polygonal knots in 3-space. -/
def IsTriangleMove (K K' : Set E) : Prop :=
  ∃ A B C : E, IsFreeTriangle K A B C ∧ K' = pushEdge K A B C

end Published.PolygonalKnot
