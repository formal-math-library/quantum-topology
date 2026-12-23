import Canon.FiniteGauge.StateSpace.Sanity
import Canon.Published2.FiniteGauge.StateTensor

/-!
# Tests for the state space of a disjoint union
-/

namespace Published2.StateTensorTest

open _root_.FiniteGauge AlgebraicTopology BordismB groupCohomology
open Published2.FiniteGauge
open scoped InnerProductSpace TensorProduct

variable {G : Type*} [Group G] [Finite G] {d : ℕ} (α : (Fin (d + 1) → G) → Circle)
  (hα : IsMulCocycleOf (1 : G →* MulAut Circle) α) (Y Y' : ClosedOrientedManifold d)

/-- The dimension of the state space is multiplicative. -/
theorem finrank_sum : Module.finrank ℂ (StateSpace α hα (Y.sum Y')) =
    Module.finrank ℂ (StateSpace α hα Y) * Module.finrank ℂ (StateSpace α hα Y') := by
  rw [← (stateTensorEquiv α hα Y Y').toLinearEquiv.finrank_eq, Module.finrank_tensorProduct]

/-- For the symmetric group on three letters two tori have 64 states. -/
theorem finrank_two_tori : Module.finrank ℂ (StateSpace (1 : (Fin 3 → Equiv.Perm (Fin 3)) → Circle)
    (isMulCocycleOf_one 1 3) (flatTorus.sum flatTorus)) = 64 := by
  rw [finrank_sum, StateSpace.finrank_flatTorus_of_one_perm_three]

/-- The value at a pure tensor is the product of the values. -/
theorem stateTensorEquiv_tmul_apply (f : StateSpace α hα Y) (f' : StateSpace α hα Y')
    (τ : PathTransport (Y.carrier ⊕ Y'.carrier) G) (y : singularChain Y.carrier d)
    (y' : singularChain Y'.carrier d) :
    stateTensorEquiv α hα Y Y' (f ⊗ₜ f') τ
        (singularChainPush d (ContinuousMap.sumInl : C(Y.carrier, Y.carrier ⊕ Y'.carrier)) y +
          singularChainPush d (ContinuousMap.sumInr : C(Y'.carrier, Y.carrier ⊕ Y'.carrier)) y') =
      f (τ.comap ContinuousMap.sumInl) y * f' (τ.comap ContinuousMap.sumInr) y' :=
  productState_apply f f' τ y y'

end Published2.StateTensorTest
