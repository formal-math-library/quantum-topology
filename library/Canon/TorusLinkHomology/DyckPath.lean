/-
Rational Dyck paths and the statistics entering Mellit's formula for the homology of torus knots.
-/
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Group.Prod
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Int.Basic
import Mathlib.Data.List.Sections

/-!
# Rational Dyck paths

For natural numbers `m` and `n`, an `(m, n)`-Dyck path is a lattice path from `(0, 0)` to `(m, n)`
with unit steps to the right and upwards that never goes below the diagonal, the line joining its
two end points. This file defines the finite set of these paths and four statistics on them:
the area, the outer vertices (with the subset `vStar`), the crossing number `kLine` of a vertex and
the number `hPlus`.

A path is represented by the list of its steps, each `(1, 0)` (horizontal) or `(0, 1)` (vertical).
Positions relative to the diagonal are measured by `RationalDyck.level`.
-/

namespace RationalDyck

/-- The integer `m * y - n * x` attached to the lattice point `p = (x, y)`. It is zero on the line
through `(0, 0)` and `(m, n)`, positive above it, and takes the same value at two points exactly
when they lie on one line parallel to it; its absolute value is the distance of `p` from that line
multiplied by the length of the segment from `(0, 0)` to `(m, n)`. -/
def level (m n : ℕ) (p : ℕ × ℕ) : ℤ :=
  (m : ℤ) * p.2 - (n : ℤ) * p.1

/-- The lattice point reached from the origin by the first `i` steps of the path `π`; for `i`
beyond the number of steps this is the end point. -/
def vertex (π : List (ℕ × ℕ)) (i : ℕ) : ℕ × ℕ :=
  (π.take i).sum

/-- The finite set of `(m, n)`-Dyck paths: the paths from `(0, 0)` to `(m, n)` with `m + n` steps,
each one unit to the right or one unit up, all of whose vertices lie on or above the diagonal (for
such a path this is the same as the whole path lying on or above it).

See more: mellit-homology-of-torus-knots p.7
Convention: a path is the list of its steps, (1, 0) or (0, 1), from the origin; a vertex (x, y) is on or above the diagonal when n * x ≤ m * y, which for m ≥ 1 says y ≥ (n / m) * x. -/
def dyckPaths (m n : ℕ) : Finset (List (ℕ × ℕ)) :=
  ((List.replicate (m + n) [(1, 0), (0, 1)]).sections.filter fun π =>
    π.sum = (m, n) ∧ ∀ p ∈ π.inits, 0 ≤ level m n p.sum).toFinset

/-- The area of a path with respect to the diagonal of the `m × n` box: the number of unit lattice
squares that lie between the path and the diagonal. The square with lower left corner
`c = (x, y)` is counted when its lower right corner `(x + 1, y)` is on or above the diagonal and
the path passes through a point `(x, h)` with `y + 1 ≤ h`, so that the square is below the
horizontal step of the path over it.

See more: mellit-homology-of-torus-knots p.8
Convention: defined for every list of steps; the squares counted are those of the m × n box, which for an (m, n)-Dyck path are all the squares between the path and the diagonal. -/
def area (m n : ℕ) (π : List (ℕ × ℕ)) : ℕ :=
  ((Finset.range m ×ˢ Finset.range n).filter fun c =>
    0 ≤ level m n (c.1 + 1, c.2) ∧
      ∃ i ≤ π.length, (vertex π i).1 = c.1 ∧ c.2 + 1 ≤ (vertex π i).2).card

/-- The outer vertices of a path: the lattice points at which a vertical step is immediately
followed by a horizontal step.

See more: mellit-homology-of-torus-knots p.8
Convention: defined by the same rule for every list of steps; the source leaves outer vertices undefined: they are taken to be the corners where a vertical step is followed by a horizontal one, pointing away from the diagonal, which its p.9 calls external vertices. -/
def outerVertices (π : List (ℕ × ℕ)) : Finset (ℕ × ℕ) :=
  ((Finset.range π.length).filter fun i =>
    π[i]? = some (0, 1) ∧ π[i + 1]? = some (1, 0)).image fun i => vertex π (i + 1)

/-- The set `v*(π)`: the outer vertices of `π` other than the one farthest from the diagonal.

See more: mellit-homology-of-torus-knots p.8
Convention: defined by the same rule for every list of steps and all m, n: an outer vertex is kept when some outer vertex has a strictly larger level; on a Dyck path with m, n coprime exactly one has the largest level, and were several to share it all of them would be left out. -/
def vStar (m n : ℕ) (π : List (ℕ × ℕ)) : Finset (ℕ × ℕ) :=
  (outerVertices π).filter fun v => ∃ w ∈ outerVertices π, level m n v < level m n w

/-- The number `k(v)` of a lattice point `v` with respect to a path `π`: the number of vertical
steps of `π` that are crossed, at an interior point, by the line through `v` parallel to the
diagonal.

See more: mellit-homology-of-torus-knots p.8
Convention: defined by the same count for every list of steps and every lattice point v; a step counts only when the line meets it strictly between its end points, so the vertical step ending at v is not counted: as in the source's proof (p.9), k is 0 at the outer vertex farthest from the diagonal. -/
def kLine (m n : ℕ) (π : List (ℕ × ℕ)) (v : ℕ × ℕ) : ℕ :=
  ((Finset.range π.length).filter fun i =>
    π[i]? = some (0, 1) ∧ level m n (vertex π i) < level m n v ∧
      level m n v < level m n (vertex π (i + 1))).card

/-- The number `h₊(π)`: the number of pairs formed by a horizontal step and a later vertical step
of `π` such that some line parallel to the diagonal meets both of them.

See more: mellit-homology-of-torus-knots p.8
Convention: defined by the same count for every list of steps; steps are closed segments, so a line through an end point of a step meets it, which changes nothing on a Dyck path with m, n coprime; the horizontal step is to the left of the vertical one exactly when it comes earlier along the path. -/
def hPlus (m n : ℕ) (π : List (ℕ × ℕ)) : ℕ :=
  ((Finset.range π.length ×ˢ Finset.range π.length).filter fun s =>
    s.1 < s.2 ∧ π[s.1]? = some (1, 0) ∧ π[s.2]? = some (0, 1) ∧
      level m n (vertex π s.2) ≤ level m n (vertex π s.1) ∧
      level m n (vertex π (s.1 + 1)) ≤ level m n (vertex π (s.2 + 1))).card

end RationalDyck
