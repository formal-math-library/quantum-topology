import Mathlib.RingTheory.Bialgebra.Basic

universe u v

namespace AlgHom

section Integrals

variable {R : Type u} {A : Type v} [CommRing R] [Ring A] [Algebra R A] (ε : A →ₐ[R] R)

/-- The left integrals in the algebra `A` with counit (character) `ε`: the `I ∈ A` with
`x * I = ε x • I` for every `x ∈ A`. For a Hopf algebra `ε` is `Bialgebra.counitAlgHom`.
EGNO's base is a field; here it is any commutative ring `R`.
Not claimed: that a nonzero left integral exists or is unique up to a scalar (EGNO
Proposition 6.5.3, for finite-dimensional quasi-Hopf algebras); the submodule can be `⊥`.
These are elements of `A`, not functionals on `A` (integrals in the dual).
See more: egno-tensor-categories, §6.5, Definition 6.5.1.
Catalogue: qt-def-integral-in-a-hopf-algebra. -/
def leftIntegrals : Submodule R A where
  carrier := {I : A | ∀ x : A, x * I = ε x • I}
  add_mem' {I J} hI hJ x := by rw [mul_add, hI x, hJ x, smul_add]
  zero_mem' x := by simp only [mul_zero, smul_zero]
  smul_mem' c I hI x := by rw [mul_smul_comm, hI x, smul_comm]

/-- The right integrals in the algebra `A` with counit (character) `ε`: the `I ∈ A` with
`I * x = ε x • I` for every `x ∈ A`.
EGNO's base is a field; here it is any commutative ring `R`. These are elements of `A`, not
functionals on `A`.
Not claimed: that a nonzero right integral exists or is unique up to a scalar (EGNO
Proposition 6.5.3), nor any relation to the left integrals; that an antiautomorphism of `A`
preserving `ε` exchanges the two (EGNO's unnumbered note directly after Definition 6.5.1) is a
statement, not part of this definition.
See more: egno-tensor-categories, §6.5, Definition 6.5.1.
Catalogue: qt-def-integral-in-a-hopf-algebra. -/
def rightIntegrals : Submodule R A where
  carrier := {I : A | ∀ x : A, I * x = ε x • I}
  add_mem' {I J} hI hJ x := by rw [add_mul, hI x, hJ x, smul_add]
  zero_mem' x := by simp only [zero_mul, smul_zero]
  smul_mem' c I hI x := by rw [smul_mul_assoc, hI x, smul_comm]

/-- Membership in the left integrals, unfolded.
See more: egno-tensor-categories, §6.5, Definition 6.5.1.
Catalogue: qt-def-integral-in-a-hopf-algebra. -/
@[simp] theorem mem_leftIntegrals {I : A} :
    I ∈ ε.leftIntegrals ↔ ∀ x : A, x * I = ε x • I := Iff.rfl

/-- Membership in the right integrals, unfolded.
See more: egno-tensor-categories, §6.5, Definition 6.5.1.
Catalogue: qt-def-integral-in-a-hopf-algebra. -/
@[simp] theorem mem_rightIntegrals {I : A} :
    I ∈ ε.rightIntegrals ↔ ∀ x : A, I * x = ε x • I := Iff.rfl

end Integrals

end AlgHom
