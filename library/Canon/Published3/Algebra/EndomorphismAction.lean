import Mathlib.Algebra.GroupWithZero.Action.End
import Mathlib.Algebra.Group.Nat.Hom
import Mathlib.Algebra.Ring.Action.Basic

/-!
# The action of the natural numbers by the powers of an endomorphism

The skew polynomial ring `R[X; φ]` of an endomorphism `φ` of a ring `R` consists of the polynomials
with coefficients on the left, multiplied by the rule `X a = φ(a) X`.  In Mathlib the endomorphism
enters through an action of the natural numbers on `R`.

## Main definition

* `Published3.endomorphismAction φ`: the action of the natural numbers by the powers of `φ`.
-/

namespace Published3

/-- The **action of the natural numbers on a ring by the powers of an endomorphism** `φ`: the number
`n` acts by `φ ^ n`.  With this action Mathlib's skew polynomials over `R` are the skew polynomial
ring `R[X; φ]`, in which `X a = φ(a) X`.

See more: standard notion (the endomorphism of a skew polynomial ring: Lorensen and Öinert, The rank condition
and strong rank conditions for Ore extensions, arXiv:2505.21030, §0 (Introduction); Edixhoven–van
der Geer–Moonen, Abelian Varieties) -/
abbrev endomorphismAction {R : Type*} [Semiring R] (φ : R →+* R) :
    MulSemiringAction (Multiplicative ℕ) R :=
  MulSemiringAction.compHom R (powersHom (R →+* R) φ)

end Published3
