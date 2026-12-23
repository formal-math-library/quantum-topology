import Canon.RingTheory.Filtration.AssociatedGraded
import Mathlib.Algebra.Polynomial.Basis
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Tactic.Linarith

namespace CompatiblyOrderedWidening

open Polynomial

/-- The unit `2` of the semiring `ℚ≥0` of non-negative rationals, standing in for `q^{1/2}`.
See more: Lê, Triangular decomposition of skein algebras, §4.2, proof of Proposition 4.4 (p. 20).
Catalogue: qt-def-compatibly-ordered-basis-of-an-algebra. -/
def twoUnit : ℚ≥0ˣ := Units.mk0 2 two_ne_zero

/-- An instance outside the source's case: the monomial basis `{Xⁿ}` of `ℚ≥0[X]` over `ℚ≥0`,
indexed by `ℕ` with its usual order, is compatibly ordered for the unit `v = 2`, since
`Xⁱ Xʲ = X^{i+j} = 2⁰ • X^{i+j}`.
See more: Lê, Triangular decomposition of skein algebras, §4.2, proof of Proposition 4.4 (p. 20).
Catalogue: qt-def-compatibly-ordered-basis-of-an-algebra. -/
theorem isCompatiblyOrdered_nnrat : (basisMonomials ℚ≥0).IsCompatiblyOrdered twoUnit where
  add_le_add hi hj := Nat.add_le_add hi hj
  mul_eq i j := ⟨0, by simp [coe_basisMonomials, monomial_mul_monomial]⟩

/-- The source's standing assumption fails at this instance: `R = ℚ≥0` is not a ring, since
`1` has no additive inverse in it.
See more: Lê, Triangular decomposition of skein algebras, §4.2, proof of Proposition 4.4 (p. 20).
Catalogue: qt-def-compatibly-ordered-basis-of-an-algebra. -/
theorem not_exists_neg_one_nnrat : ¬ ∃ x : ℚ≥0, 1 + x = 0 := by
  rintro ⟨x, hx⟩
  have h := congrArg (fun y : ℚ≥0 => (y : ℚ)) hx
  simp only [NNRat.coe_add, NNRat.coe_one, NNRat.coe_zero] at h
  linarith [NNRat.coe_nonneg x]

/-- The unit `v = 2` of the witness is not `1`. The witness uses only the exponent `k = 0`, so this
fact is not used by `isCompatiblyOrdered_nnrat`.
See more: Lê, Triangular decomposition of skein algebras, §4.2, proof of Proposition 4.4 (p. 20).
Catalogue: qt-def-compatibly-ordered-basis-of-an-algebra. -/
theorem twoUnit_ne_one : twoUnit ≠ 1 := fun h => by
  have := congrArg Units.val h
  rw [twoUnit, Units.val_mk0, Units.val_one] at this
  norm_num at this

end CompatiblyOrderedWidening
