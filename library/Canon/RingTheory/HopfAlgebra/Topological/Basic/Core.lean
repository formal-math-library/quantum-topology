import Canon.Topology.Algebra.Module.TopologicallyFree
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.LinearAlgebra.TensorPower.Basic
import Mathlib.RingTheory.TensorProduct.Basic

open TensorProduct

universe u v

noncomputable section

variable {k : Type u} [Field k]

local notation "𝔥" => Ideal.span {(PowerSeries.X : PowerSeries k)}

abbrev CompletedTensorProduct (k : Type u) [Field k] (V W : Type*) [AddCommGroup V]
    [Module (PowerSeries k) V] [AddCommGroup W] [Module (PowerSeries k) W] :=
  AdicCompletion (Ideal.span {(PowerSeries.X : PowerSeries k)}) (V ⊗[PowerSeries k] W)

@[inherit_doc] notation:100 V " ⊗̂[" k "] " W:100 => CompletedTensorProduct k V W

namespace CompletedTensorProduct

variable {M N P Q : Type*} [AddCommGroup M] [Module (PowerSeries k) M] [AddCommGroup N]
  [Module (PowerSeries k) N] [AddCommGroup P] [Module (PowerSeries k) P] [AddCommGroup Q]
  [Module (PowerSeries k) Q]

def map (f : M →ₗ[PowerSeries k] N) : AdicCompletion 𝔥 M →ₗ[PowerSeries k] AdicCompletion 𝔥 N :=
  (AdicCompletion.map 𝔥 f).restrictScalars (PowerSeries k)

def extend (f : M →ₗ[PowerSeries k] AdicCompletion 𝔥 N) :
    AdicCompletion 𝔥 M →ₗ[PowerSeries k] AdicCompletion 𝔥 N :=
  haveI := AdicCompletion.isAdicComplete (M := N)
    (Submodule.fg_span_singleton (PowerSeries.X : PowerSeries k))
  (AdicCompletion.ofLinearEquiv 𝔥 (AdicCompletion 𝔥 N)).symm.toLinearMap ∘ₗ map f

variable (M N) in
def tensorRight : AdicCompletion 𝔥 M ⊗[PowerSeries k] N →ₗ[PowerSeries k] M ⊗̂[k] N :=
  TensorProduct.lift <| LinearMap.mk₂ (PowerSeries k)
    (fun x n => map ((TensorProduct.mk (PowerSeries k) M N).flip n) x)
    (fun _ _ _ => map_add _ _ _) (fun _ _ _ => map_smul _ _ _)
    (fun x _ _ => by rw [map_add]; obtain ⟨a, rfl⟩ := AdicCompletion.mk_surjective 𝔥 M x; rfl)
    (fun _ x _ => by rw [map_smul]; obtain ⟨a, rfl⟩ := AdicCompletion.mk_surjective 𝔥 M x; rfl)

variable (M N) in
def tensorLeft : M ⊗[PowerSeries k] AdicCompletion 𝔥 N →ₗ[PowerSeries k] M ⊗̂[k] N :=
  map (TensorProduct.comm _ N M).toLinearMap ∘ₗ tensorRight N M ∘ₗ
    (TensorProduct.comm _ _ _).toLinearMap

variable (M N) in
def tensor : AdicCompletion 𝔥 M ⊗[PowerSeries k] AdicCompletion 𝔥 N →ₗ[PowerSeries k] M ⊗̂[k] N :=
  extend (tensorLeft M N) ∘ₗ tensorRight M (AdicCompletion 𝔥 N)

def tensorMap (f : M →ₗ[PowerSeries k] AdicCompletion 𝔥 P)
    (g : N →ₗ[PowerSeries k] AdicCompletion 𝔥 Q) : M ⊗̂[k] N →ₗ[PowerSeries k] P ⊗̂[k] Q :=
  extend (tensor P Q ∘ₗ TensorProduct.map f g)

end CompletedTensorProduct
