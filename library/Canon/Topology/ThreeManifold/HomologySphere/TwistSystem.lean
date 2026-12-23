import Canon.Hopf.AdjointAction
import Canon.Topology.Knot.BottomTangle.Hopf
import Canon.Topology.ThreeManifold.HomologySphere.TwistSystem.SignedClosedLink


open TensorProduct CompletedTensorProduct

universe u v
noncomputable section

def TensorPower.ofTmul {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] :
    M ⊗[R] M →ₗ[R] ⨂[R]^2 M :=
  TensorPower.mulEquiv.toLinearMap ∘ₗ TensorProduct.map
    (PiTensorProduct.subsingletonEquiv (s := fun _ : Fin 1 => M) 0).symm.toLinearMap
    (PiTensorProduct.subsingletonEquiv (s := fun _ : Fin 1 => M) 0).symm.toLinearMap

namespace TopologicalHopfAlgebra

variable {k : Type u} [Field k] {H : Type v} [Ring H] [Algebra (PowerSeries k) H]
  (𝓗 : TopologicalHopfAlgebra k H)

local notation "𝔥" => Ideal.span {(PowerSeries.X : PowerSeries k)}
local notation "ι" => AdicCompletion.of 𝔥

structure ClaspPresentation (R : H ⊗̂[k] H) (r : Hˣ) (X : Subalgebra (PowerSeries k) H) where
  index : Type v
  left : index → X
  right : index → X
  left_zeroConvergent : PowerSeries.IsZeroConvergent k fun i => (left i : H)
  right_zeroConvergent : PowerSeries.IsZeroConvergent k fun i => (right i : H)
  left_basis : Module.IsTopologicalBasis (k := k) left
  right_basis : Module.IsTopologicalBasis (k := k) right
  hasAdicSum : ∃ c,
    (∃ D, (Quot.mk _ D : BottomTangle 2) = Quot.mk _ BottomTangleDiagram.cPlus ∧
      𝓗.IsUniversalInvariant R r D (map TensorPower.ofTmul c)) ∧
    @HasSum _ _ _ ((𝔥).adicModuleTopology (H ⊗̂[k] H))
      (fun i => ι _ ((left i : H) ⊗ₜ (right i : H))) c (SummationFilter.unconditional _)

structure IsCoreSubalgebra (R : H ⊗̂[k] H) (r : Hˣ) (X : Subalgebra (PowerSeries k) H) : Prop where
  isHopfSubalgebra : 𝓗.IsHopfSubalgebra X
  adStable : ∀ (x : H), ∀ y ∈ X, (haveI := 𝓗.isAdicComplete
    Hopf.adjointAction 𝔥 𝓗.comul 𝓗.antipode (ι _ (x ⊗ₜ y))) ∈ X
  rMatrix_mem : R ∈ @closure _ ((𝔥).adicModuleTopology (H ⊗̂[k] H))
    (LinearMap.range (ι _ ∘ₗ TensorProduct.map X.val.toLinearMap X.val.toLinearMap) :
      Set (H ⊗̂[k] H))
  balancedElement_mem : 𝓗.drinfeldElement R * ↑r⁻¹ ∈ X
  nonempty_claspPresentation : Nonempty (𝓗.ClaspPresentation R r X)

def ClaspPresentation.IsClaspForm {𝓗 : TopologicalHopfAlgebra k H} {R : H ⊗̂[k] H} {r : Hˣ}
    {X : Subalgebra (PowerSeries k) H} (P : 𝓗.ClaspPresentation R r X)
    (L : (⨅ n : ℕ, Subalgebra.toSubmodule X ⊔ (𝔥) ^ n • ⊤ : Submodule (PowerSeries k) H)
      →ₗ[PowerSeries k] X →ₗ[PowerSeries k] PowerSeries k) : Prop :=
  ∀ x : (⨅ n : ℕ, Subalgebra.toSubmodule X ⊔ (𝔥) ^ n • ⊤ : Submodule (PowerSeries k) H),
    @HasSum _ _ _ ((𝔥).adicModuleTopology H) (fun i => L x (P.left i) • (P.right i : H))
      (x : H) (SummationFilter.unconditional _)

structure IsTwistSystem (R : H ⊗̂[k] H) (r : Hˣ) (X : Submodule (PowerSeries k) H)
    (T : ℤˣ → X →ₗ[PowerSeries k] PowerSeries k) : Prop where
  topologicallyFree : Module.TopologicallyFree k X
  adStable : ∀ (x : H), ∀ y ∈ X, (haveI := 𝓗.isAdicComplete
    Hopf.adjointAction 𝔥 𝓗.comul 𝓗.antipode (ι _ (x ⊗ₜ y))) ∈ X
  adInvariant : ∀ ε (x : H) (y : X), T ε ⟨_, adStable x y y.2⟩ = 𝓗.counit x * T ε y
  contract : ∃ c : X ⊗̂[k] H,
    (∃ D, (Quot.mk _ D : BottomTangle 2) = Quot.mk _ BottomTangleDiagram.cPlus ∧
      𝓗.IsUniversalInvariant R r D
        (map TensorPower.ofTmul (map (TensorProduct.map X.subtype .id) c))) ∧ ∀ ε,
    𝓗.ofCompletion (map ((TensorProduct.lid _ H).toLinearMap ∘ₗ TensorProduct.map (T ε) .id) c) =
      ((r ^ (ε : ℤ) : Hˣ) : H)

end TopologicalHopfAlgebra
