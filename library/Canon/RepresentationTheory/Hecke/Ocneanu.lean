import Canon.RepresentationTheory.Hecke.Parameters


noncomputable section

open LaurentPolynomial

namespace CoxeterSystem

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

def normalizedStandardBasis (x : W) : cs.heckeAlgebra :=
  ((cs.exists_isReduced x).choose.map cs.heckeGenerator).prod

end CoxeterSystem

namespace DiscreteEquivariantBundle

variable {k Γ X : Type*} [DecidableEq X] {E : X → Type*} [Field k] [Group Γ] [MulAction Γ X]
  [∀ x, AddCommGroup (E x)] [∀ x, Module k (E x)] (D : DiscreteEquivariantBundle k Γ E)

def orbitComponent (C : MulAction.orbitRel.Quotient Γ (X × X)) : Submodule k D.heckeAlgebra where
  carrier := {φ | ∀ x x', (x', x) ∉ C.orbit →
    DFinsupp.lapply x' ∘ₗ (φ : Module.End k (Π₀ y, E y)) ∘ₗ DFinsupp.lsingle x = 0}
  zero_mem' := fun _ _ _ ↦ by
    simp only [ZeroMemClass.coe_zero, LinearMap.zero_comp, LinearMap.comp_zero]
  add_mem' := fun {φ ψ} hφ hψ x x' h ↦ by
    rw [Subalgebra.coe_add, LinearMap.add_comp, LinearMap.comp_add, hφ x x' h, hψ x x' h,
      add_zero]
  smul_mem' := fun c φ hφ x x' h ↦ by
    rw [Subalgebra.coe_smul, LinearMap.smul_comp, LinearMap.comp_smul, hφ x x' h, smul_zero]

end DiscreteEquivariantBundle

def MulAction.orbitRel.Quotient.IsFinitary {Γ X : Type*} [Group Γ] [MulAction Γ X]
    (C : MulAction.orbitRel.Quotient Γ (X × X)) : Prop :=
  ∀ x : X, {x' : X | (x', x) ∈ C.orbit}.Finite
