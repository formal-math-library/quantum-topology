/-
Peripheral elements of the fundamental group of the thrice-punctured sphere.
-/
import Mathlib.Algebra.Group.Conj
import Mathlib.Data.Fin.VecNotation
import Mathlib.GroupTheory.FreeGroup.Basic

/-!
# Peripheral elements of the group of the thrice-punctured sphere

The fundamental group of the sphere with three punctures is free on two loops `x`, `y` which go
once around the first and the second puncture; the product `x y` goes once around the third.  An
element of the group is peripheral when it is freely homotopic to a loop that stays near one
puncture.  In the complete hyperbolic structure of the surface the holonomy of a peripheral element
other than `1` is parabolic, so these elements are also called parabolic.

## Main definitions

* `Published3.ThricePuncturedSphere.loop`: the loops around the three punctures.
* `Published3.ThricePuncturedSphere.IsPeripheral`: the peripheral elements.
-/

namespace Published3.ThricePuncturedSphere

/-- The loops around the three punctures of the thrice-punctured sphere, in its fundamental group,
the free group on two letters `x` and `y`: they are `x`, `y` and `x y`. -/
def loop : Fin 3 → FreeGroup (Fin 2) :=
  ![FreeGroup.of 0, FreeGroup.of 1, FreeGroup.of 0 * FreeGroup.of 1]

/-- A word in the free group on two letters `x` and `y`, the fundamental group of the
thrice-punctured sphere, is *peripheral*, or *parabolic*, if it is conjugate to a power of one of
the three loops `x`, `y`, `x y` around the punctures.  The exponent is any integer, so the trivial
word is peripheral.

See more: standard textbooks
Convention: the three punctures are encircled by the generators `x`, `y` and by their product `x y`; the trivial element counts as peripheral. -/
def IsPeripheral (w : FreeGroup (Fin 2)) : Prop :=
  ∃ (i : Fin 3) (n : ℤ), IsConj (loop i ^ n) w

end Published3.ThricePuncturedSphere
