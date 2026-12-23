import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.GroupTheory.FreeAbelianGroup
import Mathlib.RepresentationTheory.Basic
import Mathlib.RingTheory.TensorProduct.Finite
import Mathlib.RingTheory.TwoSidedIdeal.Operations
import Mathlib.Tactic.Group

noncomputable section

open scoped TensorProduct

universe u

namespace MonoidAlgebra

variable (k : Type*) {G : Type*} [Semiring k] [Group G] [Fintype G]

def classSum (c : ConjClasses G) : MonoidAlgebra k G := by
  classical
  exact ∑ g ∈ Finset.univ.filter (fun g => ConjClasses.mk g = c), single g 1

end MonoidAlgebra

structure ConjEquivariantBundle (k G : Type*) [Field k] [Group G] [Fintype G] where
  carrier : Type u
  [addCommGroup : AddCommGroup carrier]
  [module : Module k carrier]
  [finite : Module.Finite k carrier]
  ρ : Representation k G carrier
  proj : G → Module.End k carrier
  proj_mul_self : ∀ g, proj g * proj g = proj g
  proj_mul_proj_of_ne : ∀ g h, g ≠ h → proj g * proj h = 0
  sum_proj : ∑ g, proj g = 1
  ρ_mul_proj : ∀ g h, ρ g * proj h = proj (g * h * g⁻¹) * ρ g

attribute [instance] ConjEquivariantBundle.addCommGroup ConjEquivariantBundle.module
  ConjEquivariantBundle.finite

namespace ConjEquivariantBundle

variable {k G : Type*} [Field k] [Group G] [Fintype G]

def fiber (V : ConjEquivariantBundle.{u} k G) (g : G) : Submodule k V.carrier :=
  LinearMap.range (V.proj g)

structure Hom (V W : ConjEquivariantBundle.{u} k G) where
  toLinearMap : V.carrier →ₗ[k] W.carrier
  comm_ρ : ∀ g, toLinearMap ∘ₗ V.ρ g = W.ρ g ∘ₗ toLinearMap
  comm_proj : ∀ g, toLinearMap ∘ₗ V.proj g = W.proj g ∘ₗ toLinearMap

@[reducible] def mul (V W : ConjEquivariantBundle.{u} k G) : ConjEquivariantBundle.{u} k G :=
  have key : ∀ g h : G, (∑ a, TensorProduct.map (V.proj a) (W.proj (a⁻¹ * g))) *
      (∑ b, TensorProduct.map (V.proj b) (W.proj (b⁻¹ * h))) =
      ∑ a, TensorProduct.map (V.proj a) (W.proj (a⁻¹ * g) * W.proj (a⁻¹ * h)) := by
    intro g h
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum, Finset.sum_eq_single a]
    · rw [← TensorProduct.map_mul, V.proj_mul_self]
    · intro b _ hb
      rw [← TensorProduct.map_mul, V.proj_mul_proj_of_ne a b (Ne.symm hb),
        TensorProduct.map_zero_left]
    · intro ha
      exact absurd (Finset.mem_univ a) ha
  { carrier := V.carrier ⊗[k] W.carrier
    ρ := Representation.tprod V.ρ W.ρ
    proj := fun g => ∑ a, TensorProduct.map (V.proj a) (W.proj (a⁻¹ * g))
    proj_mul_self := fun g => by
      rw [key]
      simp only [W.proj_mul_self]
    proj_mul_proj_of_ne := fun g h hgh => by
      rw [key]
      refine Finset.sum_eq_zero fun a _ => ?_
      rw [W.proj_mul_proj_of_ne _ _ fun e => hgh (mul_left_cancel e),
        TensorProduct.map_zero_right]
    sum_proj := by
      rw [Finset.sum_comm]
      have hsh : ∀ a : G, ∑ g, TensorProduct.map (V.proj a) (W.proj (a⁻¹ * g)) =
          ∑ b, TensorProduct.map (V.proj a) (W.proj b) := fun a =>
        Fintype.sum_equiv (Equiv.mulLeft a⁻¹) _ _ fun _ => rfl
      simp only [hsh]
      rw [← TensorProduct.map_one, ← V.sum_proj, ← W.sum_proj]
      simp only [← TensorProduct.mapBilinear_apply, map_sum, LinearMap.sum_apply]
      exact Finset.sum_comm
    ρ_mul_proj := fun g h => by
      rw [Representation.tprod_apply, Finset.mul_sum, Finset.sum_mul]
      refine Fintype.sum_equiv (MulAut.conj g).toEquiv _ _ fun a => ?_
      simp only [MulEquiv.toEquiv_eq_coe, MulEquiv.coe_toEquiv, MulAut.conj_apply]
      rw [← TensorProduct.map_mul, ← TensorProduct.map_mul, V.ρ_mul_proj, W.ρ_mul_proj,
        show (g * a * g⁻¹)⁻¹ * (g * h * g⁻¹) = g * (a⁻¹ * h) * g⁻¹ by group] }

instance : Mul (ConjEquivariantBundle.{u} k G) := ⟨mul⟩

variable (k G)

def splitRelations : Set (FreeAbelianGroup (ConjEquivariantBundle.{u} k G)) :=
  {r | ∃ (V V₁ V₂ : ConjEquivariantBundle.{u} k G) (i₁ : Hom V₁ V) (i₂ : Hom V₂ V),
    Function.Bijective (i₁.toLinearMap.coprod i₂.toLinearMap) ∧
    r = .of V - .of V₁ - .of V₂}

abbrev GrothendieckGroup : Type _ :=
  FreeAbelianGroup (ConjEquivariantBundle.{u} k G) ⧸ AddSubgroup.closure (splitRelations k G)

variable {k G} in
def toGrothendieckGroup (V : ConjEquivariantBundle.{u} k G) : GrothendieckGroup.{u} k G :=
  QuotientAddGroup.mk (FreeAbelianGroup.of V)

abbrev LusztigAlgebra : Type _ :=
  (TwoSidedIdeal.span (splitRelations.{u} k G)).ringCon.Quotient

def grothendieckGroupToLusztigAlgebra :
    GrothendieckGroup.{u} k G →+ LusztigAlgebra.{u} k G :=
  QuotientAddGroup.lift _
    { toFun := fun x => (x : LusztigAlgebra.{u} k G)
      map_zero' := RingCon.coe_zero _
      map_add' := RingCon.coe_add _ }
    ((AddSubgroup.closure_le _).2 fun _ hr =>
      (RingCon.eq _).2 ((TwoSidedIdeal.mem_iff _ _).1 (TwoSidedIdeal.subset_span hr)))

end ConjEquivariantBundle
