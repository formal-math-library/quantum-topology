import Canon.Lemmas.Tangle.Higher.Rectilinear
import Canon.TangleGeneral.Continuous.Proofs.Marked.Member
import Canon.TangleGeneral.Continuous.Proofs.PushLabel

/-!
# Values carried by maps of the times

An action of maps of the vectors of times on values says how values follow a change of the
coordinates.  The paths of planes follow paths of such maps, and inverse paths of maps undo each
other strictly.

## Main definitions

* `TangleGeneral.Higher.TwistAction k n V`: actions of maps of coordinates on values.

## Main results

* `TangleGeneral.Continuous.pushPath_pushPath_eq_self`: pushing along inverse maps undoes pushing.
-/

open HigherBord ContinuousLinearMap
open TangleGeneral.Continuous
open TangleGeneral.Labels (PathSpace)
open scoped unitInterval ContDiff

noncomputable section

namespace TangleGeneral.Higher

variable {k n : ℕ}

/-- A continuous action of maps of the vectors of times on values. -/
structure TwistAction (k n : ℕ) (V : Type) [TopologicalSpace V] where
  /-- The value carried by a map. -/
  act : (EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + n)) →L[ℝ] EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + n))) →
    V → V
  /-- The identity keeps the values. -/
  act_one : ∀ v, act 1 v = v
  /-- Invertible maps compose. -/
  act_act : ∀ A B, IsUnit A → IsUnit B → ∀ v, act B (act A v) = act (B * A) v
  /-- Values follow invertible maps continuously. -/
  continuous_act : ∀ {Y : Type} [TopologicalSpace Y]
    {A : Y → EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + n)) →L[ℝ]
      EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + n))} {v : Y → V},
    Continuous A → (∀ y, IsUnit (A y)) → Continuous v → Continuous fun y ↦ act (A y) (v y)

end TangleGeneral.Higher

namespace TangleGeneral.Continuous

variable {k n : ℕ}

/-- Pushing along inverse maps undoes pushing. -/
theorem pushPath_pushPath_eq_self
    {A B : C(I, EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + n)) →L[ℝ]
      EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + n)))}
    (hA : ∀ τ v, A τ v = 0 → v = 0) (hB : ∀ τ v, B τ v = 0 → v = 0)
    (h : ∀ τ, B τ * A τ = 1) (γ : PlanePath k n) : pushPath B hB (pushPath A hA γ) = γ :=
  ContinuousMap.ext fun τ ↦ RealGrassmannian.eq_of_toSubmodule_eq <| by
    refine (toSubmodule_pushPlane (L := B τ) (pushPath A hA γ τ) fun v _ ↦ hB τ v).trans ?_
    rw [show (pushPath A hA γ τ).toSubmodule = _ from
      toSubmodule_pushPlane (L := A τ) (γ τ) fun v _ ↦ hA τ v,
      Submodule.orthogonal_orthogonal, ← Submodule.map_comp,
      show (B τ).toLinearMap.comp (A τ).toLinearMap = LinearMap.id from
        LinearMap.ext fun v ↦ DFunLike.congr_fun (h τ) v,
      Submodule.map_id, Submodule.orthogonal_orthogonal]

end TangleGeneral.Continuous
