/-
Lattice links: polygonal links made of edges of the cubic lattice, and their elementary moves.
-/
import Mathlib.Analysis.Convex.Segment
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.List.Cycle

/-!
# Lattice links

A lattice polygon is a closed polygon in space whose vertices are points of the lattice `ℤ³` and
whose edges have unit length.  It is given by the cyclic list of its vertices.  A lattice link is a
finite family of lattice polygons that are self-avoiding and pairwise disjoint; with one polygon it
is a lattice knot.

The elementary moves change a lattice link inside one unit square of the lattice: an edge of the
link is replaced by the three other edges of the square, or two consecutive edges by the two
others.  Together with the inverse of the first move they are the moves of the BFACF algorithm.

## Main definitions

* `Published2.LatticeLink.IsLatticeLink c`: the closed walks `c i` form a lattice link.
* `Published2.LatticeLink.carrier c`: the polygonal link in `ℝ³`, as a set of points.
* `Published2.LatticeLink.IsEdgePush c c'`, `Published2.LatticeLink.IsCornerFlip c c'`: the
  elementary moves.
-/

namespace Published2.LatticeLink

variable {n : ℕ}

/-- The closed walks `c 0, …, c (n - 1)`, each given by the cyclic list of the points of `ℤ³` that
it visits, form a *lattice link* with `n` components: the steps have unit length, no walk returns
to a point before it closes, different walks have no point in common, and each walk has at least
three vertices, so that it is a polygon and not an edge run to and fro.

See more: hass-lagarias-pippenger-complexity p.3
Convention: the vertices are listed cyclically, so a component has a direction and no first vertex; there may be no component. -/
structure IsLatticeLink (c : Fin n → Cycle (Fin 3 → ℤ)) : Prop where
  /-- Each polygon has at least three vertices. -/
  three_le_length (i : Fin n) : 3 ≤ (c i).length
  /-- Consecutive vertices are at distance one. -/
  chain (i : Fin n) : (c i).Chain fun a b => ∑ k, |b k - a k| = 1
  /-- No polygon visits a vertex twice. -/
  nodup (i : Fin n) : (c i).Nodup
  /-- Different polygons have no vertex in common. -/
  disjoint {i j : Fin n} (hij : i ≠ j) {a : Fin 3 → ℤ} (ha : a ∈ c i) : a ∉ c j

/-- The polygonal link in `ℝ³` with the vertex lists `c 0, …, c (n - 1)`: the union of the straight
edges that join consecutive points of a list.

See more: hass-lagarias-pippenger-complexity p.3
Convention: a set of points, without direction and numbering of the components; it is defined for all cyclic lists of lattice points, the source's case being a lattice link. -/
def carrier (c : Fin n → Cycle (Fin 3 → ℤ)) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | ∃ (i : Fin n) (a b : Fin 3 → ℤ) (l : List (Fin 3 → ℤ)), c i = (a :: b :: l : List _) ∧
    x ∈ segment ℝ !₂[(a 0 : ℝ), a 1, a 2] !₂[(b 0 : ℝ), b 1, b 2]}

/-- The lattice link `c'` arises from `c` by *pushing an edge* across a unit square of the lattice:
the edge of `c` from `a` to `b` is replaced by the three other edges of the square with the vertices
`a`, `a + e`, `b + e`, `b`, where `e` is a unit vector orthogonal to the edge and neither `a + e` nor
`b + e` lies on `c`.  The component becomes longer by two edges.

See more: standard textbooks
Convention: of the two mutually inverse moves, the one that makes the link longer; defined for all cyclic lists of lattice points, the case meant being a lattice link `c`. -/
def IsEdgePush (c c' : Fin n → Cycle (Fin 3 → ℤ)) : Prop :=
  ∃ (i : Fin n) (a b e : Fin 3 → ℤ) (l : List (Fin 3 → ℤ)),
    ∑ k, |e k| = 1 ∧ ∑ k, e k * (b k - a k) = 0 ∧ (∀ j, a + e ∉ c j ∧ b + e ∉ c j) ∧
    c i = (a :: b :: l : List _) ∧ c' i = (a :: (a + e) :: (b + e) :: b :: l : List _) ∧
    ∀ j ≠ i, c' j = c j

/-- The lattice link `c'` arises from `c` by *flipping a corner* across a unit square of the lattice:
the corner `a`, `p`, `b` of `c`, where the edges `a p` and `p b` are orthogonal, is replaced by the
corner `a`, `a + b - p`, `b` on the other side of the square, whose vertex `a + b - p` does not lie on
`c`.

See more: standard textbooks
Convention: defined for all cyclic lists of lattice points, the case meant being a lattice link `c`. -/
def IsCornerFlip (c c' : Fin n → Cycle (Fin 3 → ℤ)) : Prop :=
  ∃ (i : Fin n) (a p b : Fin 3 → ℤ) (l : List (Fin 3 → ℤ)),
    ∑ k, (p k - a k) * (b k - p k) = 0 ∧ (∀ j, a + b - p ∉ c j) ∧
    c i = (a :: p :: b :: l : List _) ∧ c' i = (a :: (a + b - p) :: b :: l : List _) ∧
    ∀ j ≠ i, c' j = c j

end Published2.LatticeLink
