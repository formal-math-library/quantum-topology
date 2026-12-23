import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Prod
import Mathlib.Order.Interval.Finset.Nat

/-!
# Rational Dyck paths and their statistics

For natural numbers `m` and `n`, the lattice points of the plane are compared with the diagonal
of the `m × n` box through the integer `d(x, y) = m * y - n * x`, here `DyckPath.slant`. An
`(m, n)`-Dyck path walks from `(0, 0)` to `(m, n)` by unit steps to the right and upwards and
never visits a lattice point at which `d` is negative. Mellit's formula for the homology of the
`(m, n)` torus knot is a sum over these paths, weighted by four statistics.

## Main definitions

* `TriplyGraded.DyckPath m n`: the `(m, n)`-Dyck paths, each given by the list of its steps.
* `TriplyGraded.DyckPath.area`: the number of unit squares between the path and the diagonal.
* `TriplyGraded.DyckPath.vStar`: the outer vertices of the path, without those farthest from the
  diagonal.
* `TriplyGraded.DyckPath.k`: the number of vertical steps of the path that the line through a
  given lattice point parallel to the diagonal crosses.
* `TriplyGraded.DyckPath.hPlus`: the number of pairs of a horizontal step and a later vertical
  step that one line parallel to the diagonal crosses.

## Implementation notes

A path is stored as its list of steps, and its vertices are the partial sums of that list
(`DyckPath.vertex`). A line parallel to the diagonal is a level set `d = c`; it passes through the
interior of a step exactly when `c` lies strictly between the values of `d` at the two ends of the
step, which are `DyckPath.stepLow` and `DyckPath.stepHigh`. All definitions make sense for every
pair of natural numbers; coprimality and positivity of `m` and `n` are left to the statements
that use them.
-/

namespace TriplyGraded

/-- The integer `d(x, y) = m * y - n * x` of a lattice point `p = (x, y)`. It is zero on the
diagonal, the line through `(0, 0)` and `(m, n)`, and positive above it, and two points have the
same value exactly when they lie on one line parallel to the diagonal. -/
def DyckPath.slant (m n : ℕ) (p : ℤ × ℤ) : ℤ :=
  (m : ℤ) * p.2 - (n : ℤ) * p.1

/-- `DyckPath.IsWord m n w` says that `w` is the list of steps of an `(m, n)`-Dyck path: each
entry of `w` is the horizontal step `(1, 0)` or the vertical step `(0, 1)`, the entries add up to
`(m, n)`, and `d` is nonnegative at every vertex, the vertices being the sums of the initial
segments of `w`. -/
def DyckPath.IsWord (m n : ℕ) (w : List (ℤ × ℤ)) : Prop :=
  (∀ s ∈ w, s = (1, 0) ∨ s = (0, 1)) ∧ w.sum = ((m : ℤ), (n : ℤ)) ∧
    ∀ u ∈ w.inits, 0 ≤ DyckPath.slant m n u.sum

instance DyckPath.IsWord.instDecidable (m n : ℕ) (w : List (ℤ × ℤ)) :
    Decidable (DyckPath.IsWord m n w) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- An `(m, n)`-Dyck path: a lattice path that starts at `(0, 0)`, ends at `(m, n)`, moves by
steps `(1, 0)` and `(0, 1)` only, and at each of whose vertices `(x, y)` the integer
`d(x, y) = m * y - n * x` is nonnegative, so that the path never passes strictly below the
diagonal. The path is recorded by the list of its steps in the order in which they are walked.

See more: mellit-homology-of-torus-knots p.7
See more: mellit-homology-of-torus-knots p.8
Convention: m and n are arbitrary natural numbers and the path condition is the cleared inequality d ≥ 0 at every vertex; neither coprimality nor positivity is imposed here. -/
structure DyckPath (m n : ℕ) where
  /-- The steps of the path, in the order in which they are walked. -/
  steps : List (ℤ × ℤ)
  /-- The steps are unit steps to the right or upwards, they lead from `(0, 0)` to `(m, n)`, and
  `d` is nonnegative at every vertex on the way. -/
  isWord_steps : DyckPath.IsWord m n steps

namespace DyckPath

variable {m n : ℕ}

/-- The vertex that the path reaches after its first `i` steps. For `i = 0` it is `(0, 0)`, and
for `i` at least the number of steps it is the end point `(m, n)`. -/
def vertex (π : DyckPath m n) (i : ℕ) : ℤ × ℤ :=
  (π.steps.take i).sum

/-- The smaller of the two values of `d` at the ends of the `i`-th step of the path (steps are
counted from `0`). -/
def stepLow (π : DyckPath m n) (i : ℕ) : ℤ :=
  min (slant m n (π.vertex i)) (slant m n (π.vertex (i + 1)))

/-- The larger of the two values of `d` at the ends of the `i`-th step of the path. The line
`d = c` passes through the interior of that step exactly when `π.stepLow i < c < π.stepHigh i`. -/
def stepHigh (π : DyckPath m n) (i : ℕ) : ℤ :=
  max (slant m n (π.vertex i)) (slant m n (π.vertex (i + 1)))

/-- The area of a Dyck path: the number of unit lattice squares between the path and the
diagonal. A unit square is named by its bottom-right corner `c = (x, y)`, with `1 ≤ x ≤ m` and
`0 ≤ y < n`; it is counted when `d(x, y) ≥ 0` and it lies below the path, that is, when the
horizontal step of the path that ends above `c`, at a point `(x, h)`, has `y < h`.

See more: mellit-homology-of-torus-knots p.7
See more: mellit-homology-of-torus-knots p.8
Convention: a unit square is recorded by its bottom-right corner (x, y), and only the squares of the m × n box, with 1 ≤ x ≤ m and 0 ≤ y < n, are looked at. -/
def area (π : DyckPath m n) : ℕ :=
  ((Finset.Icc 1 m ×ˢ Finset.range n).filter fun c =>
    0 ≤ slant m n ((c.1 : ℤ), (c.2 : ℤ)) ∧
      ∃ i < π.steps.length, π.steps[i]? = some (1, 0) ∧
        (π.vertex (i + 1)).1 = (c.1 : ℤ) ∧ (c.2 : ℤ) < (π.vertex (i + 1)).2).card

/-- The outer vertices of a Dyck path: the vertices at which a vertical step ends and a
horizontal step starts. Walking along the path, these are the vertices where `d` has a local
maximum. -/
def outerVertices (π : DyckPath m n) : Finset (ℤ × ℤ) :=
  ((Finset.range π.steps.length).filter fun i =>
    π.steps[i]? = some (0, 1) ∧ π.steps[i + 1]? = some (1, 0)).image fun i => π.vertex (i + 1)

/-- The set `v*(π)`: the outer vertices of the path `π` other than those at which `d` takes its
largest value among the outer vertices. For coprime positive `m` and `n` exactly one outer vertex
is left out.

See more: mellit-homology-of-torus-knots p.7
See more: mellit-homology-of-torus-knots p.8
Convention: when several outer vertices share the largest value of d, all of them are left out. -/
def vStar (π : DyckPath m n) : Finset (ℤ × ℤ) :=
  π.outerVertices.filter fun v => ∃ w ∈ π.outerVertices, slant m n v < slant m n w

/-- The number `k(p)` of a lattice point `p` with respect to a Dyck path `π`: the number of
vertical steps of `π` whose interior meets the line through `p` parallel to the diagonal. The
`i`-th step is counted when it is vertical and `d(p)` lies strictly between the values of `d` at
its two ends.

See more: mellit-homology-of-torus-knots p.7
See more: mellit-homology-of-torus-knots p.8
Convention: p is any point of ℤ × ℤ, on the path or not; a step that the line meets only at an end point is not counted. -/
def k (π : DyckPath m n) (p : ℤ × ℤ) : ℕ :=
  ((Finset.range π.steps.length).filter fun i =>
    π.steps[i]? = some (0, 1) ∧ π.stepLow i < slant m n p ∧ slant m n p < π.stepHigh i).card

/-- The number `h₊(π)` of a Dyck path `π`: the number of pairs formed by a horizontal step and a
vertical step that is walked later, such that some line parallel to the diagonal meets the
interiors of both. Such a line `d = c`, with `c` a real number, exists exactly when the larger of
the two lower ends is less than the smaller of the two upper ends of the ranges of `d` on the
two steps.

See more: mellit-homology-of-torus-knots p.7
See more: mellit-homology-of-torus-knots p.8
Convention: the horizontal step lies to the left of the vertical one when it comes earlier along the path; the levels c of the lines are real numbers, not only integers. -/
def hPlus (π : DyckPath m n) : ℕ :=
  ((Finset.range π.steps.length ×ˢ Finset.range π.steps.length).filter fun s =>
    s.1 < s.2 ∧ π.steps[s.1]? = some (1, 0) ∧ π.steps[s.2]? = some (0, 1) ∧
      max (π.stepLow s.1) (π.stepLow s.2) < min (π.stepHigh s.1) (π.stepHigh s.2)).card

end DyckPath

end TriplyGraded
