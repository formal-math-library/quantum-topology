/-
Joint cumulants.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Ring.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Order.Partition.Finpartition

/-!
# Joint cumulants

The joint cumulant of finitely many random variables is the part of their joint moment that does not
come from smaller sets of variables.  It is a polynomial in the moments: an alternating sum over the
partitions of the set of variables.

## Main definition

* `Published2.Cumulant.jointCumulant m s`: the joint cumulant of the variables in `s`.
-/

open Finset
open scoped Nat

namespace Published2.Cumulant

variable {ι R : Type*} [DecidableEq ι] [CommRing R]

/-- The **joint cumulant** of the variables in the finite set `s`, in terms of the joint moments
`m`, where `m B` is the expectation of the product of the variables in `B`:
`κ(s) = ∑_P (-1)^(|P| - 1) (|P| - 1)! ∏_{B ∈ P} m(B)`,
the sum over the partitions `P` of `s` into nonempty blocks.

See more: standard textbooks
Convention: the moments are any values in a commutative ring; for no variables, where cumulants are not considered, the formula gives one. -/
def jointCumulant (m : Finset ι → R) (s : Finset ι) : R :=
  ∑ P : Finpartition s,
    (-1) ^ (P.parts.card - 1) * ((P.parts.card - 1)! : R) * ∏ B ∈ P.parts, m B

end Published2.Cumulant
