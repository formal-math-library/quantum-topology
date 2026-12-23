import Canon.Lemmas.Links2.FiniteGauge.ProductState
import Mathlib.Analysis.InnerProductSpace.TensorProduct

/-!
# The state space of a disjoint union

In the gauge theory with finite gauge group twisted by a cocycle, the state space of a disjoint
union of closed oriented manifolds is the tensor product of their state spaces.

## Main definition

* `Published2.FiniteGauge.stateTensorEquiv α hα Y Y'`: the isometry from the tensor product of the
  state spaces of `Y` and `Y'` to the state space of `Y ⊔ Y'`.
-/

namespace Published2.FiniteGauge

open _root_.FiniteGauge AlgebraicTopology BordismB
open scoped InnerProductSpace TensorProduct

variable {G : Type*} [Group G] [Finite G] {d : ℕ} {α : (Fin (d + 1) → G) → Circle}
  {hα : groupCohomology.IsMulCocycleOf (1 : G →* MulAut Circle) α}

/-- The linear map on the tensor product given by the products of states. -/
private noncomputable def tensorMap (Y Y' : ClosedOrientedManifold d) :
    StateSpace α hα Y ⊗[ℂ] StateSpace α hα Y' →ₗ[ℂ] StateSpace α hα (Y.sum Y') :=
  TensorProduct.lift <| LinearMap.mk₂ ℂ productState
    (fun _ _ _ => Subtype.ext (funext fun _ => funext fun _ => add_mul _ _ _))
    (fun _ _ _ => Subtype.ext (funext fun _ => funext fun _ => mul_assoc _ _ _))
    (fun _ _ _ => Subtype.ext (funext fun _ => funext fun _ => mul_add _ _ _))
    (fun _ _ _ => Subtype.ext (funext fun _ => funext fun _ => mul_left_comm _ _ _))

private theorem inner_tensorMap {Y Y' : ClosedOrientedManifold d}
    (s t : StateSpace α hα Y ⊗[ℂ] StateSpace α hα Y') :
    ⟪tensorMap Y Y' s, tensorMap Y Y' t⟫_ℂ = ⟪s, t⟫_ℂ := by
  induction s with
  | zero => simp
  | add s s' hs hs' => rw [map_add, inner_add_left, hs, hs', inner_add_left]
  | tmul f f' =>
    induction t with
    | zero => simp
    | add t t' ht ht' => rw [map_add, inner_add_right, ht, ht', inner_add_right]
    | tmul g g' => exact inner_productState f g f' g'

private theorem surjective_tensorMap (Y Y' : ClosedOrientedManifold d) :
    Function.Surjective (tensorMap (α := α) (hα := hα) Y Y') := fun g => by
  obtain ⟨c, hc⟩ := exists_eq_sum_productState (Module.finBasis ℂ (StateSpace α hα Y)) g
  refine ⟨∑ i, Module.finBasis ℂ (StateSpace α hα Y) i ⊗ₜ c i, ?_⟩
  rw [map_sum, hc]
  rfl

/-- The natural isometry `E(Y) ⊗ E(Y') ≅ E(Y ⊔ Y')` from the tensor product of the state spaces of
two closed oriented manifolds to the **state space of their disjoint union**, in the gauge theory
with finite gauge group twisted by the cocycle `α`.  It sends `f ⊗ f'` to the product of the states
`f` and `f'`.

See more: freed-quinn-finite-gauge-group p.12 -/
noncomputable def stateTensorEquiv (α : (Fin (d + 1) → G) → Circle)
    (hα : groupCohomology.IsMulCocycleOf (1 : G →* MulAut Circle) α)
    (Y Y' : ClosedOrientedManifold d) :
    StateSpace α hα Y ⊗[ℂ] StateSpace α hα Y' ≃ₗᵢ[ℂ] StateSpace α hα (Y.sum Y') :=
  LinearIsometryEquiv.ofSurjective ((tensorMap Y Y').isometryOfInner inner_tensorMap)
    (surjective_tensorMap Y Y')

@[simp]
theorem stateTensorEquiv_tmul {Y Y' : ClosedOrientedManifold d} (f : StateSpace α hα Y)
    (f' : StateSpace α hα Y') : stateTensorEquiv α hα Y Y' (f ⊗ₜ f') = productState f f' := rfl

end Published2.FiniteGauge
