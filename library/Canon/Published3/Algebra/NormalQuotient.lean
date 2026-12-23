import Canon.Published3.Algebra.NormalElement
import Mathlib.RingTheory.Ideal.Maps

/-!
# Quotients by a left regular normal element

The quotient of a ring by a normal element that can be cancelled is the noncommutative version of
the quotient of a commutative ring by an element that is not a zero divisor.

## Main definitions

* `Published3.IsNormalQuotient π z`: the homomorphism `π : A → B` is onto with the kernel `z A`.
-/

namespace Published3

/-- The ring homomorphism `π : A → B` is the quotient by a normal element `z` that is left regular:
it is onto, and its kernel is `z A`.

See more: standard textbooks
Convention: only left regularity is asked for, `z a = 0` implies `a = 0`; in a Noetherian ring a normal element is then regular on both sides. -/
structure IsNormalQuotient {A B : Type*} [Ring A] [Ring B] (π : A →+* B) (z : A) : Prop where
  /-- The homomorphism is onto. -/
  surjective : Function.Surjective π
  /-- The element is normal. -/
  isNormalElement : IsNormalElement z
  /-- The element can be cancelled on the left. -/
  regular : IsLeftRegular z
  /-- The kernel consists of the multiples of the element. -/
  mem_ker_iff (a : A) : a ∈ RingHom.ker π ↔ ∃ b, z * b = a

end Published3
