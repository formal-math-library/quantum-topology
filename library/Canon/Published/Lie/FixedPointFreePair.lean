/-
Commuting automorphisms of a Lie algebra without a common fixed vector.
-/
import Mathlib.Algebra.Lie.Basic
import Mathlib.GroupTheory.OrderOfElement

/-!
# Fixed-point-free pairs of automorphisms of a Lie algebra

An elliptic solution `r` of the classical Yang-Baxter equation with values in a simple complex Lie
algebra is multiplied by an automorphism of the Lie algebra when its argument moves by a period of
its lattice of poles.  The automorphisms of two generating periods commute, have finite order and
fix no common nonzero vector.

## Main definitions

* `Published.Lie.IsFixedPointFreePair A B`: the automorphisms `A` and `B` commute, have finite order,
  and fix no common nonzero vector.
-/

namespace Published.Lie

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

/-- The automorphisms `A` and `B` of the Lie algebra `L` are a **fixed-point-free pair**: they
commute, both have finite order, and no nonzero element of `L` is fixed by both of them.

See more: abedin-geometrization-solutions-generalized p.55
Convention: stated for the automorphisms of every Lie algebra over a commutative ring; the source has a simple complex Lie algebra of finite dimension. -/
structure IsFixedPointFreePair (A B : L ≃ₗ⁅R⁆ L) : Prop where
  /-- The two automorphisms commute. -/
  comm : ∀ x, A (B x) = B (A x)
  /-- The first automorphism has finite order. -/
  isOfFinOrder_left : IsOfFinOrder A.toLinearEquiv
  /-- The second automorphism has finite order. -/
  isOfFinOrder_right : IsOfFinOrder B.toLinearEquiv
  /-- Only zero is fixed by both automorphisms. -/
  eq_zero : ∀ x, A x = x → B x = x → x = 0

end Published.Lie
