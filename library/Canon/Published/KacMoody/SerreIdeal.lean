/-
The Serre ideal of a free associative algebra.
-/
import Mathlib.Algebra.FreeAlgebra
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.RingTheory.TwoSidedIdeal.Operations

/-!
# The Serre ideal

The positive part of the Kac–Moody algebra of a Cartan matrix `A` has generators `e i` and the
Serre relations `(ad e i) ^ (1 - A i j) (e j) = 0`, `i ≠ j`.  Its universal enveloping algebra is
the free associative algebra on the generators modulo the two-sided ideal of these relations.

* `Published.KacMoody.serreIdeal k A`: this ideal.
-/

namespace Published.KacMoody

/-- The Serre ideal of a Cartan matrix `A` indexed by `I`, over a commutative ring `k`: the
two-sided ideal of the free associative algebra with generators `x i`, `i ∈ I`, that is generated
by the Serre elements `(ad x i) ^ (1 - A i j) (x j)` for `i ≠ j`, where `(ad x) y = x y - y x`.

See more: standard notion (Etingof, Lie groups and Lie algebras, arXiv:2201.09397, Theorem 24.2 (i) and its
proof)
Convention: any integer matrix is allowed; for `i ≠ j` with `A i j > 0`, which does not occur for a Cartan matrix, the exponent `1 - A i j` is replaced by `1`, as in Mathlib's `Matrix.ToLieAlgebra`. -/
def serreIdeal (k : Type*) [CommRing k] {I : Type*} (A : Matrix I I ℤ) :
    TwoSidedIdeal (FreeAlgebra k I) :=
  TwoSidedIdeal.span {x | ∃ i j : I, i ≠ j ∧
    x = (⁅FreeAlgebra.ι k i, ·⁆)^[(-A i j).toNat + 1] (FreeAlgebra.ι k j)}

end Published.KacMoody
