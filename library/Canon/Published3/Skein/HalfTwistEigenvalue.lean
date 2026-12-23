/-
The scalar by which a crossing of two coloured strands acts on a third colour.
-/
import Mathlib.Algebra.Ring.Units
import Mathlib.Algebra.Group.Int.Defs

/-!
# The half-twist eigenvalue

In Kauffman bracket skein theory two strands of the colours `a` and `b` can meet in a trivalent
vertex with a strand of the colour `c`.  When the two strands cross each other just before the
vertex, the crossing can be removed at the price of a scalar.

## Main definitions

* `Published3.Skein.halfTwistEigenvalue A a b c`: this scalar.
-/

namespace Published3.Skein

/-- The *half-twist eigenvalue* of the colours `a`, `b` and `c`, for the invertible variable `A` of
the Kauffman bracket: the strands `a` and `b` run into a trivalent vertex with `c` after a
left-handed half twist around each other, and this is the scalar times the vertex without the
twist.  On two strands that run in parallel the crossing acts by this scalar on the part of the
colour `c`.

See more: armond-head-tail-conjecture p.7
Convention: the colours of a vertex satisfy the triangle inequalities and have an even sum; for other colours the two halves are rounded down. -/
def halfTwistEigenvalue {R : Type*} [CommRing R] (A : Rˣ) (a b c : ℕ) : R :=
  (((-1) ^ (((a : ℤ) + b - c) / 2) *
    A ^ ((a : ℤ) + b - c + ((a : ℤ) ^ 2 + (b : ℤ) ^ 2 - (c : ℤ) ^ 2) / 2) : Rˣ) : R)

end Published3.Skein
