/-
Tests for the states of the empty manifold.
-/
import Canon.FiniteGauge.StateSpace.Sanity
import Canon.Published2.FiniteGauge.StateUnit

/-!
# Tests for the states of the empty manifold

* The values of the isomorphism and of its inverse; it preserves the inner products.
* The case of the unit object of the bordism category.
* A point may have no states: it is not isomorphic to `ℂ` for the sign of the group of two
  elements.
-/

namespace Published2.FiniteGaugeTests

universe u

open AlgebraicTopology BordismB CategoryTheory MonoidalCategory Published2.FiniteGauge
open _root_.FiniteGauge _root_.FiniteGauge.StateSpace
open scoped InnerProductSpace

variable {G : Type u} [Group G] [Finite G] {d : ℕ} {α : (Fin (d + 1) → G) → Circle}
  {hα : groupCohomology.IsMulCocycleOf (1 : G →* MulAut Circle) α}
  {S : ClosedOrientedManifold d} [IsEmpty S.carrier]

/-- A number goes to the constant state. -/
theorem stateUnitEquiv_apply (z : ℂ) (τ : PathTransport S.carrier G)
    (y : singularChain S.carrier d) : stateUnitEquiv α hα S z τ y = z :=
  rfl

/-- A state goes to its value, on any path transport and any chain. -/
theorem stateUnitEquiv_symm_apply (f : StateSpace α hα S) (τ : PathTransport S.carrier G)
    (y : singularChain S.carrier d) : (stateUnitEquiv α hα S).symm f = f τ y := by
  obtain ⟨z, rfl⟩ := (stateUnitEquiv α hα S).surjective f
  rw [LinearEquiv.symm_apply_apply]
  rfl

/-- The isomorphism preserves the inner products. -/
theorem inner_stateUnitEquiv (z w : ℂ) :
    ⟪stateUnitEquiv α hα S z, stateUnitEquiv α hα S w⟫_ℂ = ⟪z, w⟫_ℂ :=
  (isInner_inner.apply_of_isEmpty _ _ (PathTransport.trivial S.carrier G)).trans (mul_comm _ _)

/-- The unit object of the bordism category is empty, so its states are the numbers. -/
theorem exists_linearEquiv_tensorUnit (α : (Fin (d + 1) → G) → Circle)
    (hα : groupCohomology.IsMulCocycleOf (1 : G →* MulAut Circle) α) :
    ∃ e : ℂ ≃ₗ[ℂ] StateSpace α hα (𝟙_ (ClosedOrientedManifold d)), ∀ z τ y, e z τ y = z :=
  ⟨stateUnitEquiv α hα (ClosedOrientedManifold.empty d), fun _ _ _ => rfl⟩

/-- A point twisted by the sign of the group of two elements has no states but zero, so its state
space is not `ℂ`. -/
theorem isEmpty_linearEquiv_point :
    IsEmpty (ℂ ≃ₗ[ℂ] StateSpace (fun g : Fin 1 → ℤˣ => if g 0 = 1 then (1 : Circle) else -1)
      isMulCocycleOf_sign point) :=
  ⟨fun e => by
    have h := e.finrank_eq
    rw [finrank_point_sign, Module.finrank_self] at h
    exact one_ne_zero h⟩

end Published2.FiniteGaugeTests
