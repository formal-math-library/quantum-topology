import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# The character of a class with values in `ℂ / 2ℤ`

A class `ω ∈ H¹(M; ℂ/2ℤ)` gives the homomorphism `φ_ω` of `H₁(M)` to `ℂˣ` at which Turaev's
torsion is compared with the renormalised invariant at `r = 2`.

## Main definitions

* `Canon.phaseCharacter`: the homomorphism `φ_ω`, on the group ring.
-/

noncomputable section

namespace Canon

/-- The homomorphism `v ↦ exp (π i v)` of `ℂ / 2ℤ` into the non-zero complex numbers. -/
def phase : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ) →+ Additive ℂˣ :=
  QuotientAddGroup.lift _
    { toFun := fun v => Additive.ofMul
        (Units.mk0 (Complex.exp (Real.pi * Complex.I * v)) (Complex.exp_ne_zero _))
      map_zero' := congrArg Additive.ofMul (Units.ext (by simp))
      map_add' := fun v w => congrArg Additive.ofMul (Units.ext (by simp [mul_add, Complex.exp_add])) }
    ((AddSubgroup.zmultiples_le_of_mem) <| congrArg Additive.ofMul <| Units.ext <|
      show Complex.exp (Real.pi * Complex.I * 2) = 1 by
        rw [mul_right_comm, mul_comm (Real.pi : ℂ) 2, Complex.exp_two_pi_mul_I])

variable {G : Type*} [CommGroup G]

/-- The homomorphism `φ_ω` of a class `ω` with values in `ℂ / 2ℤ` on an abelian group, such as
`H₁(M)` for `ω ∈ H¹(M; ℂ/2ℤ)`: it sends `h` to `exp (π i ω(h))`, and is extended linearly to the
integral group ring.


-/
def phaseCharacter (ω : Additive G →+ ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) :
    MonoidAlgebra ℤ G →+* ℂ :=
  (MonoidAlgebra.lift ℤ ℂ G
    ((Units.coeHom ℂ).comp (AddMonoidHom.toMultiplicative (phase.comp ω)))).toRingHom

end Canon

end
