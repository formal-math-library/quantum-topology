import Canon.RingTheory.HopfAlgebra.Topological.Basic
import Mathlib.LinearAlgebra.Trace


open TensorProduct

universe u v

noncomputable section

variable {k : Type u} [Field k]

local notation "𝔥" => Ideal.span {(PowerSeries.X : PowerSeries k)}

namespace CompletedTensorProduct

variable {V W : Type*} [AddCommGroup V] [Module (PowerSeries k) V] [AddCommGroup W]
  [Module (PowerSeries k) W]

def rightSlice [IsAdicComplete 𝔥 V] (φ : W →ₗ[PowerSeries k] PowerSeries k) :
    V ⊗̂[k] W →ₗ[PowerSeries k] V :=
  (AdicCompletion.ofLinearEquiv 𝔥 V).symm.toLinearMap ∘ₗ
    map ((TensorProduct.rid _ V).toLinearMap ∘ₗ TensorProduct.map LinearMap.id φ)

def leftImage [IsAdicComplete 𝔥 V] (x : V ⊗̂[k] W) : Submodule (PowerSeries k) V :=
  ⨅ n : ℕ, (Submodule.span (PowerSeries k)
      (Set.range fun φ : W →ₗ[PowerSeries k] PowerSeries k => rightSlice φ x) ⊔ 𝔥 ^ n • ⊤)

end CompletedTensorProduct

namespace TopologicalHopfAlgebra

variable {H : Type v} [Ring H] [Algebra (PowerSeries k) H] (𝓗 : TopologicalHopfAlgebra k H)

variable (V : Type*) [AddCommGroup V] [Module (PowerSeries k) V] [Module H V]
  [IsScalarTower (PowerSeries k) H V]

def quantumTrace (R : H ⊗̂[k] H) (r : Hˣ) : H →ₗ[PowerSeries k] PowerSeries k :=
  LinearMap.trace (PowerSeries k) V ∘ₗ
    (Algebra.lsmul (PowerSeries k) (PowerSeries k) V).toLinearMap ∘ₗ
    LinearMap.mulLeft (PowerSeries k) (𝓗.drinfeldElement R * ↑r⁻¹)

end TopologicalHopfAlgebra
