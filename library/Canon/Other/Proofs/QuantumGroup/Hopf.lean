import Canon.Other.Proofs.QuantumGroup.Basic
import Canon.Other.Proofs.Lemmas.HopfAlgebra.Antipode
import Canon.Other.Proofs.Lemmas.QuantumGroup.HopfRelations
import Mathlib.RingTheory.HopfAlgebra.Basic

/-!
# The Hopf algebra structure of the quantum group

The comultiplication, counit and antipode of `U_q(R)` and the resulting instance of Mathlib's
`HopfAlgebra`, for every value of the parameter.
-/

noncomputable section

open TensorProduct MulOpposite

namespace Canon.QuantumGroup

variable {I : Type*} {D : CartanDatum I} {X : Type*} [AddCommGroup X] (R : RootDatum D X)
  {k : Type*} [Field k] (q : kˣ)

/-- The comultiplication as an algebra homomorphism. -/
def comulHom : QuantumGroup R q →ₐ[k] QuantumGroup R q ⊗[k] QuantumGroup R q :=
  lift _ _ _ (comul_rel (R := R) (q := q))

/-- The counit as an algebra homomorphism. -/
def counitHom : QuantumGroup R q →ₐ[k] k := lift _ _ _ (counit_rel (R := R) (q := q))

/-- The antipode as a homomorphism to the opposite algebra. -/
def antipodeHom : QuantumGroup R q →ₐ[k] (QuantumGroup R q)ᵐᵒᵖ :=
  lift _ _ _ (antipode_rel (R := R) (q := q))

lemma comulHom_E (i : I) :
    comulHom R q (E i) = (E i : QuantumGroup R q) ⊗ₜ[k] Ki i + 1 ⊗ₜ[k] E i := lift_E _ _ _ _ i

lemma comulHom_F (i : I) :
    comulHom R q (F i) = (F i : QuantumGroup R q) ⊗ₜ[k] 1 + K (-R.root i) ⊗ₜ[k] F i :=
  lift_F _ _ _ _ i

lemma comulHom_K (γ : X) : comulHom R q (K γ) = (K γ : QuantumGroup R q) ⊗ₜ[k] K γ :=
  lift_K _ _ _ _ γ

lemma counitHom_E (i : I) : counitHom R q (E i) = 0 := lift_E _ _ _ _ i

lemma counitHom_F (i : I) : counitHom R q (F i) = 0 := lift_F _ _ _ _ i

lemma counitHom_K (γ : X) : counitHom R q (K γ) = 1 := lift_K _ _ _ _ γ

/-- The bialgebra structure of the quantum group. -/
instance instBialgebra : Bialgebra k (QuantumGroup R q) :=
  Bialgebra.ofAlgHom (comulHom R q) (counitHom R q)
    (by
      refine algHom_ext (fun i => ?_) (fun i => ?_) fun γ => ?_ <;>
        simp [comulHom_E, comulHom_F, comulHom_K, Ki_eq, tmul_add, add_tmul,
          Algebra.TensorProduct.one_def, add_assoc])
    (by
      refine algHom_ext (fun i => ?_) (fun i => ?_) fun γ => ?_ <;>
        simp [comulHom_E, comulHom_F, comulHom_K, counitHom_E, counitHom_F, counitHom_K, Ki_eq])
    (by
      refine algHom_ext (fun i => ?_) (fun i => ?_) fun γ => ?_ <;>
        simp [comulHom_E, comulHom_F, comulHom_K, counitHom_E, counitHom_F, counitHom_K, Ki_eq])

/-- The Hopf algebra structure of the quantum group: `E_i ↦ E_i ⊗ K_i + 1 ⊗ E_i`,
`F_i ↦ F_i ⊗ 1 + K_i⁻¹ ⊗ F_i`, `K_γ ↦ K_γ ⊗ K_γ`, with antipode `E_i ↦ -E_i K_i⁻¹`,
`F_i ↦ -K_i F_i`, `K_γ ↦ K_{-γ}`.


-/
instance instHopfAlgebra : HopfAlgebra k (QuantumGroup R q) where
  antipode := antiEnd (antipodeHom R q)
  mul_antipode_rTensor_comul := by
    refine mul_antiEnd_rTensor_comul _ adjoin_generators ?_
    rintro a ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨γ, rfl⟩)
    · change LinearMap.mul' k _ (LinearMap.rTensor _ _ (comulHom R q (E i))) =
        algebraMap k _ (counitHom R q (E i))
      simp [comulHom_E, counitHom_E, antipodeHom, mul_assoc, Ki_eq]
    · change LinearMap.mul' k _ (LinearMap.rTensor _ _ (comulHom R q (F i))) =
        algebraMap k _ (counitHom R q (F i))
      simp [comulHom_F, counitHom_F, antipodeHom, Ki_eq]
    · change LinearMap.mul' k _ (LinearMap.rTensor _ _ (comulHom R q (K γ))) =
        algebraMap k _ (counitHom R q (K γ))
      simp [comulHom_K, counitHom_K, antipodeHom]
  mul_antipode_lTensor_comul := by
    refine mul_antiEnd_lTensor_comul _ adjoin_generators ?_
    rintro a ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨γ, rfl⟩)
    · change LinearMap.mul' k _ (LinearMap.lTensor _ _ (comulHom R q (E i))) =
        algebraMap k _ (counitHom R q (E i))
      simp [comulHom_E, counitHom_E, antipodeHom, Ki_eq]
    · change LinearMap.mul' k _ (LinearMap.lTensor _ _ (comulHom R q (F i))) =
        algebraMap k _ (counitHom R q (F i))
      simp [comulHom_F, counitHom_F, antipodeHom, Ki_eq, ← mul_assoc]
    · change LinearMap.mul' k _ (LinearMap.lTensor _ _ (comulHom R q (K γ))) =
        algebraMap k _ (counitHom R q (K γ))
      simp [comulHom_K, counitHom_K, antipodeHom]

variable {R q}

@[simp] lemma comul_E (i : I) :
    Coalgebra.comul (R := k) (E i : QuantumGroup R q) = E i ⊗ₜ[k] Ki i + 1 ⊗ₜ[k] E i :=
  comulHom_E R q i

@[simp] lemma comul_F (i : I) :
    Coalgebra.comul (R := k) (F i : QuantumGroup R q) = F i ⊗ₜ[k] 1 + K (-R.root i) ⊗ₜ[k] F i :=
  comulHom_F R q i

@[simp] lemma comul_K (γ : X) :
    Coalgebra.comul (R := k) (K γ : QuantumGroup R q) = K γ ⊗ₜ[k] K γ := comulHom_K R q γ

@[simp] lemma counit_E (i : I) : Coalgebra.counit (R := k) (E i : QuantumGroup R q) = 0 :=
  counitHom_E R q i

@[simp] lemma counit_F (i : I) : Coalgebra.counit (R := k) (F i : QuantumGroup R q) = 0 :=
  counitHom_F R q i

@[simp] lemma counit_K (γ : X) : Coalgebra.counit (R := k) (K γ : QuantumGroup R q) = 1 :=
  counitHom_K R q γ

@[simp] lemma antipode_E (i : I) :
    HopfAlgebra.antipode k (E i : QuantumGroup R q) = -(E i * K (-R.root i)) :=
  congrArg unop (lift_E _ _ _ (antipode_rel (R := R) (q := q)) i)

@[simp] lemma antipode_F (i : I) :
    HopfAlgebra.antipode k (F i : QuantumGroup R q) = -(Ki i * F i) :=
  congrArg unop (lift_F _ _ _ (antipode_rel (R := R) (q := q)) i)

@[simp] lemma antipode_K (γ : X) :
    HopfAlgebra.antipode k (K γ : QuantumGroup R q) = K (-γ) :=
  congrArg unop (lift_K _ _ _ (antipode_rel (R := R) (q := q)) γ)

end Canon.QuantumGroup
