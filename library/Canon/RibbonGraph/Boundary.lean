/-
Boundaries of coloured ribbon diagrams over the square, after Cooke, Excision of skein
categories and factorisation homology, Definition 1.5 (I), with the conventions on the cube that
ribbon diagrams use.
-/
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# Boundaries of ribbon diagrams over the square

A ribbon diagram over the square `[0, 1]²` lives in the cube `[0, 1]² × [0, 1]`, whose points are
triples `(x, y, t)` with `t` the height. Its ribbons end on the bottom face `t = 0` and on the
top face `t = 1`, at the points of two boundaries.

## Main definitions

* `RibbonGraphB.Boundary`: finite sets of framed, coloured, directed points of the square.
-/

open Set
open scoped Topology

universe u

namespace RibbonGraphB

/-- The number `1` for `true` and `0` for `false`. It is the parameter of the top or bottom base
of a ribbon, the second coordinate of the top or bottom base of a coupon, and the height of the
top or bottom face of the cube. -/
def level (top : Bool) : ℝ :=
  if top then 1 else 0

/-- The number `1` for `true` and `-1` for `false`: the direction in which a parameter leaves
the interval `[0, 1]` through its end `1` or `0`. -/
def outward (top : Bool) : ℝ :=
  if top then 1 else -1

/-- The closed unit square `[0, 1]²`, the domain of a coupon. -/
def unitSquare : Set (ℝ × ℝ) :=
  Icc 0 1 ×ˢ Icc 0 1

/-- The open unit square `(0, 1)²`. -/
def openSquare : Set (ℝ × ℝ) :=
  Ioo 0 1 ×ˢ Ioo 0 1

/-- The open unit cube `(0, 1)² × (0, 1)`, with points `(x, y, t)`. -/
def openCube : Set (ℝ × ℝ × ℝ) :=
  {p | (p.1, p.2.1) ∈ openSquare ∧ p.2.2 ∈ Ioo (0 : ℝ) 1}

/-- The determinant of three vectors of `ℝ³`; it is positive when they form a right-handed
basis. -/
def det3 (a b c : ℝ × ℝ × ℝ) : ℝ :=
  a.1 * (b.2.1 * c.2.2 - b.2.2 * c.2.1) - a.2.1 * (b.1 * c.2.2 - b.2.2 * c.1) +
    a.2.2 * (b.1 * c.2.1 - b.2.1 * c.1)

/-- A boundary of ribbon diagrams over the square `[0, 1]²`, which is an object of the category
of ribbon diagrams: a finite set of points of the open square, at pairwise distinct positions,
each with a framing, a colour and a direction.

An element `(p, v, X, ε)` of `pts` is the point at position `p`, framed by the non-zero tangent
vector `v` of the square, coloured by the object `X` and directed by `ε`, where `true` is the
direction `+` and `false` the direction `-`.

See more: cooke-excision-skein-categories p.5
Convention: the points lie in the open square, and a framing of a point is a non-zero tangent vector of the square at that point. -/
structure Boundary (C : Type u) where
  /-- The points, as quadruples of a position, a framing vector, a colour and a direction. -/
  pts : Set ((ℝ × ℝ) × (ℝ × ℝ) × C × Bool)
  finite : pts.Finite
  mem_openSquare (a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool) (ha : a ∈ pts) : a.1 ∈ openSquare
  framing_ne_zero (a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool) (ha : a ∈ pts) : a.2.1 ≠ 0
  position_injective (a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool) (ha : a ∈ pts)
    (b : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool) (hb : b ∈ pts) (h : a.1 = b.1) : a = b

end RibbonGraphB
