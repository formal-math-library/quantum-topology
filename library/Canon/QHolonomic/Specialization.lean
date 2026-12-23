import Canon.QHolonomic.QWeylAlgebra
import Mathlib.Algebra.MvPolynomial.Eval

/-!
# The classical specialisation of the `q`-Weyl algebra

When the parameter `q` is put equal to `1`, the two generators `Q` and `E` of the `q`-Weyl algebra
`R⟨Q, E⟩/(E Q = q Q E)` commute, and an element `P` becomes a polynomial `ε(P)` in two commuting
variables. For `R = ℤ[q^±1]` this is a ring homomorphism from the algebra of linear recursion
operators onto `ℤ[E, Q]`.

## Main definition

* `QHolonomic.QWeylAlgebra.specialization φ q hq`: the map `ε`, for a ring homomorphism `φ` of the
  scalars with `φ q = 1`.
-/

namespace QHolonomic

open MvPolynomial

variable {R S : Type*} [CommRing R] [CommRing S]

/-- The evaluation `ε` at `q = 1` of the `q`-Weyl algebra `A = R⟨Q, E⟩/(E Q = q Q E)` in one
variable: the ring homomorphism to the commutative polynomial ring `S[E, Q]` that sends `E` and
`Q` to the variables of the same names and is `φ` on the scalars, `φ : R →+* S` being a ring
homomorphism with `φ q = 1`. For `R = ℤ[q^±1]`, `S = ℤ` and `φ` the evaluation at `q = 1` it is
the map `ε : A → ℤ[E, Q]` on the algebra of linear recursions.

See more: garoufalidis-characteristic-deformation p.3
Convention: any coefficient ring is allowed, with `φ` saying how scalars are evaluated at `q = 1`; the source's case is `R = ℤ[q^±1]`, `S = ℤ`; the variable `E` is `X 0` and `Q` is `X 1`, in the order of the coordinates `(x, y)` of a point. -/
noncomputable def QWeylAlgebra.specialization (φ : R →+* S) (q : R) (hq : φ q = 1) :
    QWeylAlgebra R q Unit →+* MvPolynomial (Fin 2) S :=
  letI := φ.toAlgebra
  (QWeylAlgebra.lift (B := MvPolynomial (Fin 2) S) (Sum.elim (fun _ => X 1) fun _ => X 0) (by
    rintro a b (⟨i, rfl, rfl⟩ | ⟨i, j, hij, rfl, rfl⟩ | ⟨i, j, rfl, rfl⟩ | ⟨i, j, rfl, rfl⟩)
    · rw [map_mul, map_smul, map_mul, FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply,
        Algebra.smul_def, IsScalarTower.algebraMap_apply R S, RingHom.algebraMap_toAlgebra, hq,
        map_one, one_mul, Sum.elim_inl, Sum.elim_inr, mul_comm]
    · exact absurd (Subsingleton.elim i j) hij
    · simp
    · simp)).toRingHom

end QHolonomic
