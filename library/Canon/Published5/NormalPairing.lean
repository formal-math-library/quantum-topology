/-
Pairings of intervals of numbers and the orbit counting problem of a normal surface.
-/
import Canon.NormalSurfaces.Counting

/-!
# The interval pairings of a normal surface

Agol, Hass and Thurston count the components of a normal surface without drawing it.  The points
in which the surface meets the edges of the triangulation are numbered `1, …, N`, edge after edge.
In a face of the triangulation the arcs of the surface that cut off one corner join consecutive
points of one edge to consecutive points of another, so they give a linear bijection between two
intervals of numbers, a pairing.  Two points lie in one component of the surface exactly when
pairings and their inverses lead from the one number to the other.

## Main definitions

* `Published5.IntervalPairing`: linear bijections between intervals of natural numbers.
* `Published5.SameOrbit`: the equivalence relation that a set of pairings generates.
* `Published5.PointNumbering`: the numberings of the points of a surface on the edges.
* `Published5.PointNumbering.pairings`: the pairings that the arcs in the faces give.
-/

namespace Published5

open NormalSurfaces

/-- A **pairing**: a linear bijection `g` of the interval `[a, b]` of natural numbers onto the
interval with the ends `c = g a` and `d = g b`.  If `c ≤ d` it preserves the order and sends `x` to
`x + c - a`; if `d ≤ c` it reverses the order and sends `x` to `a + c - x`.

See more: lackenby-certification-knottedness p.72
Convention: intervals of natural numbers, with no bound `N`, and with one number at least; `c` and `d` are the images of `a` and `b`, so that they tell the direction as well as the range. -/
@[ext]
structure IntervalPairing where
  /-- The least number of the domain. -/
  a : ℕ
  /-- The greatest number of the domain. -/
  b : ℕ
  /-- The image of the least number. -/
  c : ℕ
  /-- The image of the greatest number. -/
  d : ℕ
  /-- The domain is not empty. -/
  a_le_b : a ≤ b
  /-- The range is as long as the domain and is run through upwards or downwards. -/
  linear : c + b = d + a ∨ c + a = d + b

/-- The pairing `g` sends `x` to `y`. -/
def IntervalPairing.Sends (g : IntervalPairing) (x y : ℕ) : Prop :=
  g.a ≤ x ∧ x ≤ g.b ∧ if g.c ≤ g.d then y + g.a = x + g.c else y + x = g.a + g.c

/-- Two numbers lie in one **orbit** of the set `P` of pairings: finitely many pairings of `P` and
inverses of such lead from the one to the other.

See more: lackenby-certification-knottedness p.72
Convention: stated for all natural numbers; one that lies in no domain and in no range is an orbit by itself. -/
def SameOrbit (P : Set IntervalPairing) : ℕ → ℕ → Prop :=
  Relation.EqvGen fun x y => ∃ g ∈ P, g.Sends x y

variable {n : ℕ}

/-- The number of points in which the discs that `x` counts meet the edge of the tetrahedron `t`
between the corners `i` and `j`: the discs that separate these corners. -/
def edgePoints (x : Fin n × Fin 7 → ℕ) (t : Fin n) (i j : Fin 4) : ℕ :=
  ∑ k : Fin 7 with ¬ (i ∈ discSide k ↔ j ∈ discSide k), x (t, k)

/-- The quadruple `(t, i, j, m)` stands for the point with the place `m`, counted from `0` at the
corner `i`, on the edge of the tetrahedron `t` from the corner `i` to the corner `j`.  Quadruples
stand for the same point of the triangulation when one gets from the one to the other by looking
from the other end of the edge and by passing through glued faces that contain the edge. -/
def SamePoint (G : PartialGluing n) (x : Fin n × Fin 7 → ℕ) :
    Fin n × Fin 4 × Fin 4 × ℕ → Fin n × Fin 4 × Fin 4 × ℕ → Prop :=
  Relation.EqvGen fun (t, i, j, m) q =>
    (∃ m', m + m' + 1 = edgePoints x t i j ∧ q = (t, j, i, m')) ∨
      ∃ a u σ, G.pairing (t, a) = some (u, σ) ∧ i ≠ a ∧ j ≠ a ∧ q = (u.1, σ i, σ j, m)

/-- A **numbering of the points** in which the normal surface with the coordinates `x` meets the
edges of the triangulation `G`: the edges are laid out on the real line one after the other, each
in one of its two directions, and the points on them get the numbers `1, …, N` from left to right.

See more: lackenby-certification-knottedness p.73
Convention: for any vector `x`, but there is none unless the matching equations hold; a point is given by a tetrahedron, two corners and its place, from 0, on the edge from the first to the second; places beyond the last point get the number 0. -/
structure PointNumbering (G : PartialGluing n) (x : Fin n × Fin 7 → ℕ) where
  /-- The number of points, which is the weight of the surface. -/
  N : ℕ
  /-- The number of the point with the place `m` on the edge of `t` from `i` to `j`. -/
  num : Fin n → Fin 4 → Fin 4 → ℕ → ℕ
  /-- An edge has as many points as there are discs that separate its ends. -/
  num_eq_zero_iff : ∀ t i j m, num t i j m = 0 ↔ edgePoints x t i j ≤ m
  /-- Different points have different numbers. -/
  num_eq_num_iff : ∀ t i j m u k l m', num t i j m ≠ 0 →
    (num t i j m = num u k l m' ↔ SamePoint G x (t, i, j, m) (u, k, l, m'))
  /-- Along an edge the numbers increase by one or decrease by one. -/
  num_succ : ∀ t i j,
    (∀ m, m + 1 < edgePoints x t i j → num t i j (m + 1) = num t i j m + 1) ∨
      ∀ m, m + 1 < edgePoints x t i j → num t i j m = num t i j (m + 1) + 1
  /-- The numbers are those from `1` to `N`. -/
  exists_num_eq_iff : ∀ p, p ≠ 0 → ((∃ t i j m, num t i j m = p) ↔ p ≤ N)

/-- The **pairings of a normal surface**, for a numbering of its points on the edges.  There is one
for each face, each corner of it that arcs of the surface cut off, and each order of the two edges
at this corner: it sends the points of the one edge in which those arcs end, in their order from
the corner, to those of the other edge.

See more: lackenby-certification-knottedness p.73
Convention: `a, b, c, d` are the corners of the tetrahedron `t`, the face is opposite to `a`, and the arcs cut off `b`; each bijection is listed with its inverse, which changes no orbit. -/
def PointNumbering.pairings {G : PartialGluing n} {x : Fin n × Fin 7 → ℕ}
    (ν : PointNumbering G x) : Set IntervalPairing :=
  {g | ∃ (t : Fin n) (a b c d : Fin 4), [a, b, c, d].Nodup ∧ 0 < arcsAt x t a b ∧
    ∀ p q, g.Sends p q ↔ ∃ m < arcsAt x t a b, ν.num t b c m = p ∧ ν.num t b d m = q}

end Published5
