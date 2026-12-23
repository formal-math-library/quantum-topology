/-
Graded algebras as bundled objects: an algebra with its grading by the natural numbers.
-/
import Mathlib.RingTheory.GradedAlgebra.Basic

/-!
# Graded algebras, bundled

A graded algebra over a commutative ring `k` is a `k`-algebra `A` with submodules `A_d`, one for
every natural number `d`, such that `A` is the direct sum of the `A_d`, the unit lies in `A_0` and
`A_d A_e ⊆ A_{d+e}`. The structure `NatGradedAlgebra k` is the type of these algebras, each
bundled with its grading.
-/

universe u v

/-- A **graded algebra** over `k`: a `k`-algebra `carrier` together with its homogeneous parts
`grading d`, one for every natural number `d`, for which it is a graded algebra: the algebra is
the direct sum of its parts, the unit has degree `0`, and the product of two elements of degrees
`d` and `e` has degree `d + e`.

See more: standard textbooks -/
structure NatGradedAlgebra (k : Type u) [CommRing k] where
  /-- The underlying algebra. -/
  carrier : Type v
  [ring : Ring carrier]
  [algebra : Algebra k carrier]
  /-- The part of degree `d`. -/
  grading : ℕ → Submodule k carrier
  [gradedAlgebra : GradedAlgebra grading]

namespace NatGradedAlgebra

variable {k : Type u} [CommRing k] (A : NatGradedAlgebra.{u, v} k)

instance : Ring A.carrier := A.ring

instance : Algebra k A.carrier := A.algebra

instance : GradedAlgebra A.grading := A.gradedAlgebra

end NatGradedAlgebra
