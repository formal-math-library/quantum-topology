import Canon.TangleGeneral.Continuous.Proofs.PushLabel
import Canon.TangleGeneral.Free.Proofs.Adjoints.ChangeMember

/-!
# Turned labels

A label turned by maps which are injective and end at the identity is the label pushed along them.
It is admissible for the image of the tangent space under the first map and it is continuous in
the label and the maps.

## Main results

* `TangleGeneral.Free.isPlanePath_turnLabel`: **turned labels are admissible.**
* `TangleGeneral.Free.continuous_turnLabel`: **turned labels are continuous.**
-/

open Set HigherBord Canon.Bordism TangleGeneral.Continuous
open TangleGeneral.Labels (PathSpace)
open scoped unitInterval

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Free

variable {k n : ℕ} {X : Type} [TopologicalSpace X] {π : C(X, Plane k n)}
  {L L' : Plane k n → I → TimeSpace (k + n) →L[ℝ] TimeSpace (k + n)} {z : PathSpace π}

/-- **A turned label is admissible** for a tangent space whose vectors of times are the images of
those of the old one under the first map. -/
theorem isPlanePath_turnLabel {W W' : Submodule ℝ (Ambient (k + n))}
    (hz : IsPlanePath W z.1.2) (hc : Continuous (L (z.1.2 0)))
    (hinj : ∀ τ, Function.Injective (L (z.1.2 0) τ))
    (h₁ : L (z.1.2 0) 1 = ContinuousLinearMap.id ℝ _)
    (hW : W'.map (toEuclid (k + n)).toLinearMap =
      (W.map (toEuclid (k + n)).toLinearMap).map (L (z.1.2 0) 0).toLinearMap) :
    IsPlanePath W' (turnLabel L z).1.2 := by
  rw [turnLabel_eq_pushLabel hc (fun τ _ hv ↦ (map_eq_zero_iff _ (hinj τ)).1 hv) h₁]
  change (pushPlane (L (z.1.2 0) 0) (z.1.2 0)
    fun _ _ hv ↦ hinj 0 (hv.trans (map_zero _).symm)).toSubmodule = _
  rw [toSubmodule_pushPlane, hz, Submodule.orthogonal_orthogonal, hW]

/-- **Turned labels are continuous** in the label and in the maps at the starts of the paths. -/
theorem continuous_turnLabel {Y : Type*} [TopologicalSpace Y]
    {L : Y → Plane k n → I → TimeSpace (k + n) →L[ℝ] TimeSpace (k + n)} {z : Y → PathSpace π}
    (hz : Continuous z) (hL : Continuous fun q : Y × I ↦ L q.1 ((z q.1).1.2 0) q.2)
    (hinj : ∀ y τ, Function.Injective (L y ((z y).1.2 0) τ))
    (h₁ : ∀ y, L y ((z y).1.2 0) 1 = ContinuousLinearMap.id ℝ _) :
    Continuous fun y ↦ turnLabel (L y) (z y) := by
  have hc : ∀ y, Continuous (L y ((z y).1.2 0)) := fun y ↦ hL.comp (Continuous.prodMk_right y)
  exact (continuous_pushLabel (B := fun y ↦ ⟨L y ((z y).1.2 0), hc y⟩) hz hL
    (fun y τ _ hv ↦ hinj y τ (hv.trans (map_zero _).symm)) h₁).congr
    fun y ↦ (turnLabel_eq_pushLabel (hc y) (fun τ _ hv ↦ (map_eq_zero_iff _ (hinj y τ)).1 hv)
      (h₁ y)).symm

end TangleGeneral.Free
