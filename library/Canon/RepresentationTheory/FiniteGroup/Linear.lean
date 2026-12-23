import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic
import Mathlib.LinearAlgebra.ExteriorPower.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basic
import Mathlib.LinearAlgebra.TensorPower.Symmetric
import Mathlib.RepresentationTheory.Intertwining

noncomputable section

universe u v w

namespace Representation

variable {R : Type u} {G : Type v} {V : Type w} [CommRing R] [Group G] [AddCommGroup V]
  [Module R V]

section Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def matrixRep (b : Module.Basis ι R V) (ρ : Representation R G V) :
    G →* Matrix.GeneralLinearGroup ι R :=
  (Units.map (LinearMap.toMatrixAlgEquiv b : Module.End R V →* Matrix ι ι R)).comp ρ.asGroupHom

end Matrix

section Substitution

def substSymmetric (ρ : Representation R G V) : Representation R G (SymmetricAlgebra R V) where
  toFun g := (SymmetricAlgebra.lift (SymmetricAlgebra.ι R V ∘ₗ ρ g)).toLinearMap
  map_one' := by
    have h : SymmetricAlgebra.lift (SymmetricAlgebra.ι R V ∘ₗ ρ 1) = AlgHom.id R _ := by
      apply SymmetricAlgebra.algHom_ext
      ext v
      simp only [map_one, SymmetricAlgebra.lift_comp_ι, LinearMap.coe_comp,
        Function.comp_apply, Module.End.one_apply, LinearMap.coe_coe, AlgHom.coe_id, id_eq]
    rw [h]
    rfl
  map_mul' g h := by
    have e : SymmetricAlgebra.lift (SymmetricAlgebra.ι R V ∘ₗ ρ (g * h)) =
        (SymmetricAlgebra.lift (SymmetricAlgebra.ι R V ∘ₗ ρ g)).comp
          (SymmetricAlgebra.lift (SymmetricAlgebra.ι R V ∘ₗ ρ h)) := by
      apply SymmetricAlgebra.algHom_ext
      ext v
      simp only [map_mul, SymmetricAlgebra.lift_comp_ι, LinearMap.coe_comp,
        Function.comp_apply, Module.End.mul_apply, LinearMap.coe_coe, AlgHom.coe_comp,
        SymmetricAlgebra.lift_ι_apply]
    rw [e]
    rfl

def substExterior (ρ : Representation R G V) : Representation R G (ExteriorAlgebra R V) where
  toFun g := (ExteriorAlgebra.map (ρ g)).toLinearMap
  map_one' := by
    rw [map_one, Module.End.one_eq_id, ExteriorAlgebra.map_id]
    rfl
  map_mul' g h := by
    rw [map_mul, Module.End.mul_eq_comp, ← ExteriorAlgebra.map_comp_map]
    rfl

def substSymmetricPow (ρ : Representation R G V) (n : ℕ) :
    Representation R G (SymmetricPower R (ULift.{u} (Fin n)) V) where
  toFun g :=
    { toFun := AddCon.lift _ ((SymmetricPower.mk R (ULift.{u} (Fin n)) V).toAddMonoidHom.comp
          (PiTensorProduct.map fun _ => ρ g).toAddMonoidHom) <|
        AddCon.addConGen_le.2 fun x y h => by
          rcases h with ⟨e, v⟩
          rw [AddCon.ker_rel]
          simp only [AddMonoidHom.coe_comp, LinearMap.toAddMonoidHom_coe, Function.comp_apply,
            PiTensorProduct.map_tprod]
          exact (SymmetricPower.tprod_equiv (R := R) e fun i => ρ g (v i)).symm
      map_add' := map_add _
      map_smul' := fun r x => AddCon.induction_on x fun x => by
        show SymmetricPower.mk R _ V (PiTensorProduct.map (fun _ => ρ g) (r • x)) =
          r • SymmetricPower.mk R _ V (PiTensorProduct.map (fun _ => ρ g) x)
        rw [map_smul, map_smul] }
  map_one' := by
    refine LinearMap.ext fun x => AddCon.induction_on x fun x => ?_
    show SymmetricPower.mk R _ V (PiTensorProduct.map (fun _ => ρ 1) x) = SymmetricPower.mk R _ V x
    rw [map_one, PiTensorProduct.map_one]
    rfl
  map_mul' g h := by
    refine LinearMap.ext fun x => AddCon.induction_on x fun x => ?_
    show SymmetricPower.mk R _ V (PiTensorProduct.map (fun _ => ρ (g * h)) x) =
      SymmetricPower.mk R _ V
        (PiTensorProduct.map (fun _ => ρ g) (PiTensorProduct.map (fun _ => ρ h) x))
    rw [map_mul, PiTensorProduct.map_mul]
    rfl

def substExteriorPow (ρ : Representation R G V) (n : ℕ) : Representation R G (⋀[R]^n V) where
  toFun g := exteriorPower.map n (ρ g)
  map_one' := by
    rw [map_one, Module.End.one_eq_id, exteriorPower.map_id]
    rfl
  map_mul' g h := by
    rw [map_mul, Module.End.mul_eq_comp, exteriorPower.map_comp]
    rfl

end Substitution

section Equivalence

variable {W : Type*} [AddCommGroup W] [Module R W]

def Equivalent (ρ : Representation R G V) (σ : Representation R G W) : Prop :=
  Nonempty (ρ.Equiv σ)

end Equivalence

def degree (_ρ : Representation R G V) : Cardinal.{w} :=
  Module.rank R V

end Representation
