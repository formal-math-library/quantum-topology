/-
The states of the empty manifold in finite gauge theory.
-/
import Canon.Bordism.Basic
import Canon.FiniteGauge.StateSpace
import Canon.Lemmas.FiniteGauge.Amplitude
import Canon.Lemmas.FiniteGauge.BundleIntegral
import Canon.Lemmas.FiniteGauge.SimplyConnectedTransport

/-!
# The states of the empty manifold

A manifold without points has one flat bundle and one fundamental cycle, the zero chain.  So a
state of it in the gauge theory of a finite group is a number.

## Main definition

* `Published2.FiniteGauge.stateUnitEquiv α hα S`: the linear isomorphism from the complex numbers
  to the state space of a manifold `S` without points.
-/

universe u

open AlgebraicTopology BordismB FiniteGauge

namespace Published2.FiniteGauge

variable {G : Type u} [Group G] [Finite G] {d : ℕ}

/-- The **state space of the empty manifold is `ℂ`**: the linear isomorphism from the complex
numbers to the states, in the gauge theory of a finite group twisted by the cocycle `α`, of a
closed oriented manifold `S` without points.  It sends a number to the constant function with this
value.

See more: atiyah-tqft-1988 p.6
See more: freed-quinn-finite-gauge-group p.8 -/
noncomputable def stateUnitEquiv (α : (Fin (d + 1) → G) → Circle)
    (hα : groupCohomology.IsMulCocycleOf (1 : G →* MulAut Circle) α)
    (S : ClosedOrientedManifold d) [IsEmpty S.carrier] : ℂ ≃ₗ[ℂ] StateSpace α hα S where
  toFun z := ⟨fun _ _ => z, fun _ y hy => (hy ⟨finrank_euclideanSpace_fin, by
      rw [singularChain_eq_zero_of_isEmpty y, map_zero]
      exact Submodule.zero_mem _, fun x => isEmptyElim x⟩).elim,
    fun _ _ y _ => by
      rw [singularChain_eq_zero_of_isEmpty y, chainPhase_zero_right, Circle.coe_one, one_mul],
    fun _ _ a _ => by
      rw [singularChain_eq_zero_of_isEmpty a, chainPhase_zero_right, Circle.coe_one, one_mul]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun f := f (PathTransport.trivial S.carrier G) 0
  left_inv _ := rfl
  right_inv f := Subtype.ext (funext fun τ => funext fun y => by
    change f (PathTransport.trivial S.carrier G) 0 = f τ y
    rw [singularChain_eq_zero_of_isEmpty y,
      PathTransport.eq_of_isEmpty τ (PathTransport.trivial S.carrier G)])

end Published2.FiniteGauge
