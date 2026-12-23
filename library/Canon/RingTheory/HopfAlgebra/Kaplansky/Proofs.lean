/-
Proofs of the divisibility theorems of Etingof and Gelaki.
-/
import Canon.Lemmas.Hopf.DoubleFactorizable
import Canon.Lemmas.Hopf.DoubleInvolutory
import Canon.Lemmas.Hopf.DoubleToQuasitriangular
import Canon.Lemmas.Hopf.FactorizableDivisibility
import Canon.Lemmas.Hopf.LarsonRadford
import Canon.RingTheory.HopfAlgebra.Kaplansky.Statements

/-!
# Proofs of the divisibility theorems of Etingof and Gelaki

For a semisimple Hopf algebra `H` the Drinfeld double is factorizable with involutive antipode,
so the square of the dimension of each of its simple modules divides `(dim H) ^ 2`; a universal
R-matrix makes `H` a quotient of its double.
-/

namespace HopfAlgebra

open Module TensorProduct

universe u v w

-- the freeness instance found where the statements are stated
attribute [local instance high] Module.Free.of_divisionRing

variable (k : Type u) [Field k] [IsAlgClosed k] [CharZero k]
  (H : Type v) [Ring H] [HopfAlgebra k H] [FiniteDimensional k H] [IsSemisimpleRing H]

/-- The dimension of a simple module of the Drinfeld double of a semisimple Hopf algebra `H`
divides the dimension of `H`, not only its square. -/
theorem finrank_simple_drinfeldDouble_dvd (V : Type w) [AddCommGroup V] [Module k V]
    [Module (Hopf.DrinfeldDouble k H) V] [IsScalarTower k (Hopf.DrinfeldDouble k H) V]
    (hV : IsSimpleModule (Hopf.DrinfeldDouble k H) V) : finrank k V ∣ finrank k H := by
  have hS := Hopf.isInvolutory_of_isSemisimpleRing k H
  have : Nontrivial H :=
    nontrivial_of_ne 1 0 fun h => by simpa using congrArg (Coalgebra.counit (R := k)) h
  have : IsSemisimpleRing (Hopf.DrinfeldDouble k H) :=
    Hopf.DrinfeldDouble.isSemisimpleRing_of_isInvolutory k H hS
      (Nat.cast_ne_zero.2 Module.finrank_pos.ne')
  have h := (Hopf.DrinfeldDouble.isFactorizable_rMatrix k H).sq_finrank_dvd
    (Hopf.DrinfeldDouble.isInvolutory k H hS) V
  rw [Hopf.DrinfeldDouble.finrank_eq_sq] at h
  exact (Nat.pow_dvd_pow_iff two_ne_zero).1 h

/-- Proof of `HopfAlgebra.isOfFrobeniusType_of_isUniversalRMatrix`.

Route: the published proof pulls a simple module back along Drinfeld's surjection
`f ⊗ h ↦ (f ⊗ id)(R) h` from the double, which is `Hopf.IsUniversalRMatrix.doubleHom` with
`Hopf.IsUniversalRMatrix.doubleHom_surjective` and `IsSimpleModule.finrank_dvd_of_surjective`, and
applies the theorem on simple modules of the double,
`HopfAlgebra.finrank_simple_drinfeldDouble_dvd`. That theorem rests on
`Hopf.DrinfeldDouble.isFactorizable_rMatrix` (Drinfeld), `Hopf.isInvolutory_of_isSemisimpleRing`
(Larson and Radford), `Hopf.DrinfeldDouble.isSemisimpleRing_of_isInvolutory` (Radford),
`Hopf.DrinfeldDouble.isInvolutory` and `Hopf.IsFactorizable.sq_finrank_dvd`. Departures: the
category of modules is not shown to be modular and the Verlinde formula is not used. The scalars by
which the images of characters act in a block are algebraic integers because they span a finitely
generated subring (`Hopf.isIntegral_blockHom_contractSnd`, from
`Hopf.IsUniversalRMatrix.contractSnd_monodromy_convMul`). The orthogonality of the S-matrix is
replaced by that of block traces at a normalised integral
(`Hopf.convMul_blockTrace_antipode_apply`), applied to the trace form sent by the Drinfeld map to a
central idempotent (`Hopf.isIntegral_finrank_div_sq_block`). -/
theorem isOfFrobeniusType_of_isUniversalRMatrix_proved (R : H ⊗[k] H)
    (hR : Hopf.IsUniversalRMatrix k R) : Algebra.IsOfFrobeniusType k H := fun V _ _ _ _ hV =>
  IsSimpleModule.finrank_dvd_of_surjective hR.doubleHom hR.doubleHom_surjective
    (finrank_simple_drinfeldDouble_dvd k H) V hV

/-- Proof of `HopfAlgebra.finrank_drinfeldDouble_and_isOfFrobeniusType`.

Route: the dimension is `Hopf.DrinfeldDouble.finrank_eq_sq`; the divisibility is the stronger
`HopfAlgebra.finrank_simple_drinfeldDouble_dvd`. Of the results cited for it, the theorem of Larson
and Radford on the antipode is `Hopf.isInvolutory_of_isSemisimpleRing`, Radford's theorem that the
double is semisimple is `Hopf.DrinfeldDouble.isSemisimpleRing_of_isInvolutory`, and Drinfeld's
theorems that it is quasitriangular and factorizable are
`Hopf.DrinfeldDouble.isUniversalRMatrix_rMatrix` and `Hopf.DrinfeldDouble.isFactorizable_rMatrix`.
Together they give the divisibility, by `Hopf.IsFactorizable.sq_finrank_dvd`. That Drinfeld's map is
multiplicative on characters is `Hopf.IsUniversalRMatrix.contractSnd_monodromy_convMul`. Departures:
the ribbon element, the modularity of the category of modules and the Verlinde formula are not used.
Instead the scalars by which the images of characters act in a block are algebraic integers because
they span a finitely generated subring (`Hopf.isIntegral_blockHom_contractSnd`), and the
orthogonality of block traces at a normalised integral (`Hopf.convMul_blockTrace_antipode_apply`)
takes the place of that of the S-matrix (`Hopf.isIntegral_finrank_div_sq_block`). -/
theorem finrank_drinfeldDouble_and_isOfFrobeniusType_proved :
    finrank k (Hopf.DrinfeldDouble k H) = finrank k H ^ 2 ∧
      Algebra.IsOfFrobeniusType k (Hopf.DrinfeldDouble k H) ∧
      ∀ (V : Type (max u v)) [AddCommGroup V] [Module k V]
        [Module (Hopf.DrinfeldDouble k H) V]
        [@IsScalarTower k (Hopf.DrinfeldDouble k H) V
          (@Algebra.toSMul k (Hopf.DrinfeldDouble k H) _
            (@Ring.toSemiring (Hopf.DrinfeldDouble k H) inferInstance) inferInstance) _ _],
        IsSimpleModule (Hopf.DrinfeldDouble k H) V → finrank k V ∣ finrank k H := by
  refine ⟨Hopf.DrinfeldDouble.finrank_eq_sq k H, fun V _ _ _ _ hV => ?_,
    fun V _ _ _ _ => finrank_simple_drinfeldDouble_dvd k H V⟩
  rw [Hopf.DrinfeldDouble.finrank_eq_sq]
  exact (finrank_simple_drinfeldDouble_dvd k H V hV).trans (dvd_pow_self _ two_ne_zero)

end HopfAlgebra
