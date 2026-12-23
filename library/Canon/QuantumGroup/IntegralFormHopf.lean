/-
The Hopf algebra structures on Lusztig's integral form of a quantum group and on the restricted
quantum group at a value of the parameter.
-/
import Mathlib.Data.Complex.Basic
import Mathlib.RingTheory.HopfAlgebra.TensorProduct
import Canon.QuantumGroup.Restricted
import Canon.Lemmas.QuantumGroup.IntegralFormHopf

/-!
# Lusztig's integral form and its specialisations as Hopf algebras

Let `F` be a field.  The ring `A = F[X, X⁻¹]` of Laurent polynomials is a Dedekind domain with
field of fractions `F(X)`, and Lusztig's integral form `Uq.lusztigForm F F R` of the generic
quantum group over `F(X)` is a Hopf algebra over `A`: the coproduct, the counit and the antipode
of `U_q(𝔤)` restrict to it.  By base change, the restricted quantum group at a unit `ζ` of a
commutative `ℚ`-algebra `B` is a Hopf algebra over `B`.

## Main definitions

* `QuantumGroup.Uq.lusztigFormHopfAlgebra R F`: the Hopf algebra structure over `F[X, X⁻¹]` of
  the integral form, and the instance of it.
* `QuantumGroup.RestrictedUq.hopfAlgebra R B ζ`: the Hopf algebra structure over `B` of the
  restricted quantum group at `ζ`, and the instance of it.
-/

namespace QuantumGroup

namespace Uq

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I} (R : LatticeDatum C Λ)

/-- Lusztig's integral form `U_A^res` of the generic quantum group, over the Laurent polynomials
`A = F[X, X⁻¹]` with coefficients in a field `F`, as a Hopf algebra over `A`: the coproduct, the
counit and the antipode are the restrictions of those of the quantum group `U_q(𝔤)` over `F(X)`
at `q = X`, that is, the inclusion of the integral form into `U_q(𝔤)` commutes with the three
structure maps (the coproduct landing in `U_A^res ⊗_A U_A^res`, which embeds into
`U_q(𝔤) ⊗ U_q(𝔤)`).

See more: egno-tensor-categories p.119
Convention: the Laurent polynomials have their coefficients in a field, so that they form a Dedekind domain, the integral form is flat over them and its tensor square embeds into that of the quantum group; any root datum is allowed, the source treats the rank one case. -/
@[reducible]
noncomputable def lusztigFormHopfAlgebra (F : Type*) [Field F] :
    HopfAlgebra (laurentSubalgebra F F) (lusztigForm F F R) :=
  haveI := isScalarTower (laurentSubalgebra F F) (genericParameter F) R
  haveI := Subalgebra.flat_of_isDedekindDomain (RatFunc F) (lusztigForm F F R)
  (lusztigForm F F R).hopfAlgebraOfFractionRing (K := RatFunc F)
    (comul_mem_range_tensorVal_lusztigForm (val_mem_range_algebraMap_laurentSubalgebra F F)
      (val_inv_mem_range_algebraMap_laurentSubalgebra F F))
    counit_mem_range_lusztigForm
    (antipode_mem_lusztigForm (val_mem_range_algebraMap_laurentSubalgebra F F)
      (val_inv_mem_range_algebraMap_laurentSubalgebra F F))

noncomputable instance instHopfAlgebraLusztigForm (F : Type*) [Field F] :
    HopfAlgebra (laurentSubalgebra F F) (lusztigForm F F R) :=
  lusztigFormHopfAlgebra R F

end Uq

namespace RestrictedUq

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I} (R : LatticeDatum C Λ)
  (B : Type*) [CommRing B] [Algebra ℚ B] (ζ : Bˣ)

/-- The Hopf algebra structure of the restricted quantum group `U_ζ^res` at a unit `ζ` of a
commutative `ℚ`-algebra `B`: the base change to `B` of the Hopf algebra structure of Lusztig's
integral form.  The restricted quantum group is identified with the base change
`B ⊗ U^res` of the integral form over `ℚ[X, X⁻¹]` along `X ↦ ζ`
(`RestrictedUq.rationalEquiv`, which sends `b ⊗ x` to `b ⊗ x`), and the coproduct, the counit and
the antipode are those of that integral form extended `B`-linearly.  So the coproduct of
`1 ⊗ x` is the image of the coproduct of `x`, its counit is the counit of `x` evaluated at
`X = ζ`, and its antipode is `1 ⊗ S x`.

See more: sawin-roots-of-unity p.9
Convention: `B` is an algebra over the rational numbers, as are the rings `ℚ[q]` and `ℚ[s]` at which the source specialises, the Hopf structure being taken from the integral form over Laurent polynomials with rational coefficients, which is flat; the coproduct is the source's, `Δ E_i = E_i ⊗ K_i + 1 ⊗ E_i` and `Δ F_i = F_i ⊗ 1 + K_i⁻¹ ⊗ F_i`. -/
@[reducible]
noncomputable def hopfAlgebra : HopfAlgebra B (RestrictedUq R B ζ) :=
  letI := fieldSpecializationAlgebra ℚ B ζ
  HopfAlgebra.ofAlgEquiv (rationalEquiv R B ζ).symm

noncomputable instance instHopfAlgebra : HopfAlgebra B (RestrictedUq R B ζ) :=
  hopfAlgebra R B ζ

noncomputable instance instHopfAlgebraComplex (ζ : ℂˣ) : HopfAlgebra ℂ (RestrictedUq R ℂ ζ) :=
  hopfAlgebra R ℂ ζ

end RestrictedUq

end QuantumGroup
