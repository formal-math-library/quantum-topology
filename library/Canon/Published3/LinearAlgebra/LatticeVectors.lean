/-
Reducible and breakable vectors of an integral lattice.
-/
import Mathlib.LinearAlgebra.BilinearForm.Basic

/-!
# Reducible and breakable vectors of a lattice

An integral lattice is a finitely generated free abelian group `L` with a positive definite
symmetric bilinear pairing `B : L × L → ℤ`. The norm of `v` is `B v v`.

* `Published3.IsReducibleVector B v`: the vector `v` is reducible.
* `Published3.IsBreakableVector B v`: the vector `v` is breakable.
-/

namespace Published3

variable {L : Type*} [AddCommGroup L]

/-- The vector `v` of the lattice `L` with the pairing `B` is **reducible**: it is a sum `x + y` of
two non-zero vectors whose pairing is not negative. The other vectors are the irreducible ones.

See more: greene-lens-space-realization p.12
Convention: the pairing may be any bilinear form with integer values. -/
def IsReducibleVector (B : LinearMap.BilinForm ℤ L) (v : L) : Prop :=
  ∃ x y : L, x ≠ 0 ∧ y ≠ 0 ∧ v = x + y ∧ 0 ≤ B x y

/-- The vector `v` of the lattice `L` with the pairing `B` is **breakable**: it is a sum `x + y` of
two vectors of norm at least three whose pairing is `-1`. The other vectors are the unbreakable
ones.

See more: greene-lens-space-realization p.12
Convention: the norm of `x` is the pairing of `x` with itself, without a square root; the pairing may be any bilinear form with integer values. -/
def IsBreakableVector (B : LinearMap.BilinForm ℤ L) (v : L) : Prop :=
  ∃ x y : L, 3 ≤ B x x ∧ 3 ≤ B y y ∧ v = x + y ∧ B x y = -1

end Published3
