/-
Families of elements that satisfy the relations of the braid group.
-/
import Mathlib.Algebra.Group.Defs
import Mathlib.Data.Fin.Basic

/-!
# Braid families

Artin's presentation of the braid group on `m + 1` strands has `m` generators and two kinds of
relations. A family of `m` elements of a group that satisfies these relations is the family of
values of one homomorphism out of the braid group.

## Main definitions

* `Published2.Braid.IsBraidFamily g`: the elements `g i` satisfy the relations of the braid group.
-/

namespace Published2.Braid

/-- The elements `g 0, …, g (m - 1)` of a group *satisfy the relations of the braid group* on
`m + 1` strands: elements whose indices differ by at least two commute, and neighbours satisfy the
braid relation `a b a = b a b`. These are the defining relations of the braid group, so for `m = 5`
they are those of the braid group on six strands.

See more: birman-brendle-braids-survey p.4
Convention: the elements are numbered from 0, and they may lie in any set with a multiplication. -/
structure IsBraidFamily {G : Type*} [Mul G] {m : ℕ} (g : Fin m → G) : Prop where
  /-- Elements at distance at least two commute. -/
  comm : ∀ i j : Fin m, (i : ℕ) + 2 ≤ j → g i * g j = g j * g i
  /-- The braid relation for neighbours. -/
  braid : ∀ i j : Fin m, (i : ℕ) + 1 = j → g i * g j * g i = g j * g i * g j

end Published2.Braid
