import Canon.Topology.Algebra.Module.TopologicallyFree
import Canon.RingTheory.HopfAlgebra.Topological.Basic.Core
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.LinearAlgebra.TensorPower.Basic
import Mathlib.RingTheory.TensorProduct.Basic


open TensorProduct

universe u v

noncomputable section

variable {k : Type u} [Field k]

local notation "𝔥" => Ideal.span {(PowerSeries.X : PowerSeries k)}

open CompletedTensorProduct

local notation "ι" => AdicCompletion.of 𝔥

variable (k) in
structure TopologicalHopfAlgebra (H : Type v) [Ring H] [Algebra (PowerSeries k) H] where
  topologicallyFree : Module.TopologicallyFree k H
  topologicalRank_le : Module.topologicalRank k H ≤ Cardinal.aleph0
  isAdicComplete : IsAdicComplete 𝔥 H
  comul : H →ₗ[PowerSeries k] H ⊗̂[k] H
  counit : H →ₐ[PowerSeries k] PowerSeries k
  antipode : H →ₗ[PowerSeries k] H
  coassoc : ∀ x, map (TensorProduct.assoc _ H H H).toLinearMap (tensorMap comul (ι H) (comul x)) =
    tensorMap (ι H) comul (comul x)
  comul_one : comul 1 = ι _ (1 ⊗ₜ 1)
  comul_mul : ∀ x y, comul (x * y) =
    map (LinearMap.mul' (PowerSeries k) (H ⊗[PowerSeries k] H)) (tensor _ _ (comul x ⊗ₜ comul y))
  counit_left : ∀ x, map (TensorProduct.lid _ H).toLinearMap
    (tensorMap (ι _ ∘ₗ counit.toLinearMap) (ι H) (comul x)) = ι H x
  counit_right : ∀ x, map (TensorProduct.rid _ H).toLinearMap
    (tensorMap (ι H) (ι _ ∘ₗ counit.toLinearMap) (comul x)) = ι H x
  antipode_left : ∀ x, map (LinearMap.mul' _ H) (tensorMap (ι H ∘ₗ antipode) (ι H) (comul x)) =
    ι H (algebraMap _ H (counit x))
  antipode_right : ∀ x, map (LinearMap.mul' _ H) (tensorMap (ι H) (ι H ∘ₗ antipode) (comul x)) =
    ι H (algebraMap _ H (counit x))
  antipode_bijective : Function.Bijective antipode

namespace TopologicalHopfAlgebra

variable {H : Type v} [Ring H] [Algebra (PowerSeries k) H] (𝓗 : TopologicalHopfAlgebra k H)

def ofCompletion : AdicCompletion 𝔥 H ≃ₗ[PowerSeries k] H :=
  haveI := 𝓗.isAdicComplete
  (AdicCompletion.ofLinearEquiv 𝔥 H).symm

def mul : H ⊗̂[k] H →ₗ[PowerSeries k] H :=
  𝓗.ofCompletion.toLinearMap ∘ₗ map (LinearMap.mul' _ H)

def mulIter (n : ℕ) : AdicCompletion 𝔥 (⨂[PowerSeries k]^n H) →ₗ[PowerSeries k] H :=
  𝓗.ofCompletion.toLinearMap ∘ₗ map (PiTensorProduct.lift (MultilinearMap.mkPiAlgebraFin _ n H))

def comulIter : (n : ℕ) → H →ₗ[PowerSeries k] AdicCompletion 𝔥 (⨂[PowerSeries k]^n H)
  | 0 => ι _ ∘ₗ (PiTensorProduct.isEmptyEquiv (Fin 0)).symm.toLinearMap ∘ₗ 𝓗.counit.toLinearMap
  | 1 => ι _ ∘ₗ (PiTensorProduct.subsingletonEquiv (s := fun _ : Fin 1 => H) 0).symm.toLinearMap
  | n + 2 => map ((TensorPower.cast _ H (show 1 + (n + 1) = n + 2 by omega)).toLinearMap ∘ₗ
      TensorPower.mulEquiv.toLinearMap ∘ₗ TensorProduct.map
        (PiTensorProduct.subsingletonEquiv (s := fun _ : Fin 1 => H) 0).symm.toLinearMap
        LinearMap.id) ∘ₗ
      tensorMap (ι H) (comulIter (n + 1)) ∘ₗ 𝓗.comul

def IsHopfSubalgebra (A : Subalgebra (PowerSeries k) H) : Prop :=
  Module.TopologicallyFree k A ∧ (∀ x ∈ A, 𝓗.comul x ∈ LinearMap.range
      (map (M := A ⊗[PowerSeries k] A) (TensorProduct.map A.val.toLinearMap A.val.toLinearMap))) ∧
    (∀ x ∈ A, 𝓗.antipode x ∈ A) ∧ ∀ x, 𝓗.antipode x ∈ A → x ∈ A

def drinfeldElement (R : H ⊗̂[k] H) : H :=
  𝓗.mul (tensorMap (ι H ∘ₗ 𝓗.antipode) (ι H) (map (TensorProduct.comm _ H H).toLinearMap R))

variable {V W : Type*} [AddCommGroup V] [Module (PowerSeries k) V] [Module H V]
  [IsScalarTower (PowerSeries k) H V] [AddCommGroup W] [Module (PowerSeries k) W] [Module H W]
  [IsScalarTower (PowerSeries k) H W]

variable (H) in
def completedAction : H ⊗̂[k] V →ₗ[PowerSeries k] AdicCompletion 𝔥 V :=
  map (TensorProduct.lift (Algebra.lsmul _ _ V).toLinearMap)

variable (H) in
def completedActionToSelf [IsAdicComplete 𝔥 V] : H ⊗̂[k] V →ₗ[PowerSeries k] V :=
  (AdicCompletion.ofLinearEquiv 𝔥 V).symm.toLinearMap ∘ₗ completedAction H

variable (H) in
def tensorTensorAction :
    (H ⊗̂[k] H) ⊗[PowerSeries k] (V ⊗̂[k] W) →ₗ[PowerSeries k] V ⊗̂[k] W :=
  map (TensorProduct.map (TensorProduct.lift (Algebra.lsmul _ _ V).toLinearMap)
      (TensorProduct.lift (Algebra.lsmul _ _ W).toLinearMap) ∘ₗ
    (TensorProduct.tensorTensorTensorComm _ H H V W).toLinearMap) ∘ₗ tensor _ _

def tensorAction : H →ₗ[PowerSeries k] (V ⊗̂[k] W) →ₗ[PowerSeries k] V ⊗̂[k] W :=
  TensorProduct.curry (tensorTensorAction H) ∘ₗ 𝓗.comul

abbrev trivialModule : Module H (PowerSeries k) :=
  Module.compHom (PowerSeries k) 𝓗.counit.toRingHom

variable (V) in
def invariants : Submodule (PowerSeries k) V where
  carrier := {x | ∀ a : H, a • x = 𝓗.counit a • x}
  zero_mem' a := by simp only [smul_zero]
  add_mem' {x y} hx hy a := by rw [smul_add, smul_add, hx a, hy a]
  smul_mem' c x hx a := by rw [smul_comm a c x, hx a, smul_comm]

end TopologicalHopfAlgebra
