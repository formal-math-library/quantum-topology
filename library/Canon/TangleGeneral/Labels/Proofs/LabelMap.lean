import Canon.TangleGeneral.Labels.Proofs.LabelModel
import Canon.TangleGeneral.Labels.Proofs.MemberPoint

/-!
# Moving the points of the labels of families

A map over the planes moves the points of the labels of continuous families of tangles naturally
in the intervals.

## Main definitions

* `TangleGeneral.Labels.mapPointModel f hf`: the map of the diagrams of families.
-/

open CategoryTheory Simplicial Opposite Set Canon.Bordism HigherBord HigherTangle
open TangleGeneral.Continuous
open TangleGeneral.Excision (timesInside)

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Labels

variable {k n : ℕ} {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {π : C(X, Plane k n)}
  {π' : C(Y, Plane k n)} {K K' : Fin (k + n) → ℕ}

/-- Moving the points commutes with new boxes. -/
theorem mapPoint_regridLabels (f : C(Y, X)) (hf : ∀ y, π (f y) = π' y)
    (lo hi : ∀ i, Fin (K' i + 1) → ℝ) (μ : TangMember π' K) :
    mapPoint f hf (regridLabels lo hi μ) = regridLabels lo hi (mapPoint f hf μ) := by
  refine TangMember.ext rfl (funext fun e ↦ ?_)
  by_cases he : e ∈ timesInside lo hi
  · change ((regridLabels lo hi μ).label e).map (pathMap f hf) = _
    rw [label_regridLabels_of_mem μ he, label_regridLabels_of_mem _ he]
    rfl
  · change ((regridLabels lo hi μ).label e).map (pathMap f hf) = _
    rw [label_regridLabels_of_notMem μ he, label_regridLabels_of_notMem _ he]
    rfl

/-- **Moving the points of the labels** on the diagrams of continuous families. -/
def mapPointModel (f : C(Y, X)) (hf : ∀ y, π (f y) = π' y) :
    (labelModel π').diagram ⟶ (labelModel π).diagram where
  app _ :=
    { app := fun _ ↦ ↾fun v ↦ ⟨fun s ↦ mapPoint f hf (v.1 s), isTangFamily_mapPoint f hf v.2⟩
      naturality := fun _ _ _ ↦ rfl }
  naturality _ _ _ := SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun v ↦
    Subtype.ext (funext fun s ↦ mapPoint_regridLabels f hf _ _ (v.1 s))

end TangleGeneral.Labels
