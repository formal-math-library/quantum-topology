import Canon.CombinatorialMap.SquareTorus
import Mathlib.Data.Finset.Prod
import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.Topology.Algebra.Ring.Real

/-!
# Rectangles on the square torus

An `a × b` rectangle of the `L × L` square lattice on the torus with lower left corner `v`, given
by its faces and by the sides of these faces, in the coordinates of the toric code, and the part
of the torus `(ℝ/Lℤ)²` that a set of faces covers.

## Main definitions

* `ToricCode.rectangleFaces`: the faces of a rectangle.
* `ToricCode.rectangleEdges`: the edges that are sides of faces of a rectangle.
* `ToricCode.closedRegion`: the union of the closed squares of a set of faces.
-/

namespace ToricCode

variable {L : ℕ} [NeZero L]

/-- The `m × n` block of points of `(ℤ/L)²` with lower left corner `v`: the points `v + (x, y)`
with `x < m` and `y < n`. -/
def block (v : ZMod L × ZMod L) (m n : ℕ) : Finset (ZMod L × ZMod L) :=
  (Finset.range m ×ˢ Finset.range n).image fun p => (v.1 + (p.1 : ZMod L), v.2 + (p.2 : ZMod L))

/-- The faces of the `a × b` rectangle with lower left corner `v` on the `L × L` torus: the unit
squares with lower left corners `v + (x, y)`, `0 ≤ x < a` and `0 ≤ y < b`, a face being named by
its lower left corner.

See more: standard textbooks -/
def rectangleFaces (v : ZMod L × ZMod L) (a b : ℕ) : Finset (ZMod L × ZMod L) :=
  block v a b

/-- The edges of the `a × b` rectangle with lower left corner `v` on the `L × L` torus: the sides
of its faces, that is, the edges contained in the union of its closed faces, for every `a` and
`b`.  For `1 ≤ a, b ≤ L - 2` they are the edges with both end points among the vertices
`v + (x, y)`, `0 ≤ x ≤ a` and `0 ≤ y ≤ b`; a rectangle of width `L - 1` or more leaves out edges
between two of its vertices that run outside it.

See more: standard textbooks -/
def rectangleEdges (v : ZMod L × ZMod L) (a b : ℕ) : Finset (ZMod L × ZMod L × Fin 2) :=
  {e | ∃ d, (CombinatorialMapB.squareTorus L).edge d = e ∧
    (CombinatorialMapB.squareTorus L).face d ∈ rectangleFaces v a b}

/-- The part of the torus `(ℝ/Lℤ)²` covered by a set `S` of faces of the square lattice: the union
of their closed unit squares, the face with lower left corner `(x, y)` being the image of
`[x, x + 1] × [y, y + 1]`, where `x` and `y` are the representatives in `0, …, L - 1`.  It is
defined for `L ≥ 1` alone, where `ℝ/Lℤ` is a circle.

See more: standard textbooks -/
def closedRegion {L : ℕ} [NeZero L] (S : Finset (ZMod L × ZMod L)) :
    Set (AddCircle (L : ℝ) × AddCircle (L : ℝ)) :=
  ⋃ p ∈ S, Prod.map (fun s : ℝ => (s : AddCircle (L : ℝ))) (fun s : ℝ => (s : AddCircle (L : ℝ))) ''
    (Set.Icc (p.1.val : ℝ) (p.1.val + 1) ×ˢ Set.Icc (p.2.val : ℝ) (p.2.val + 1))

end ToricCode
