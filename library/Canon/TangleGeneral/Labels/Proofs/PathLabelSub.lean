import Canon.TangleGeneral.Labels.Proofs.Invariance
import Canon.TangleGeneral.Labels.Proofs.UnionTransfer

/-!
# Labels over a piece of the space

For a map `π` to the Grassmannian and a piece `U` of its source, the tangles labelled by paths
that end over `U` are the tangles labelled by the paths of the restriction of `π` to `U`.

## Main definitions

* `TangleGeneral.Labels.pathLabels π U`: the labels whose point lies in `U`.
* `TangleGeneral.Labels.toPathLabelSub π U`: the comparison with the labels of `π` on `U`.

## Main results

* `TangleGeneral.Labels.isIso_toPathLabelSub`: the comparison is an isomorphism.
* `TangleGeneral.Labels.toPathLabelSub_inclusion`: it is natural in `U`.
-/

open CategoryTheory HigherTangle TangleGeneral.Local

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Labels

variable {r e n : ℕ} {X : Type} [TopologicalSpace X]
  (π : C(X, RealGrassmannian (r + e) (EuclideanSpace ℝ (Fin r ⊕ Fin (e + n)))))

/-- The labels whose point lies in a piece of the space. -/
abbrev pathLabels (U : Set X) : Set (PathSpace π) :=
  {z | z.1.1 ∈ U}

/-- Moving the labels of a piece into the space is an embedding. -/
theorem isEmbedding_pathMap_val (U : Set X) :
    Topology.IsEmbedding (pathMap (π := π.restrict U) (π' := π) ⟨Subtype.val,
      continuous_subtype_val⟩ fun _ ↦ rfl) :=
  .of_comp (ContinuousMap.continuous _) continuous_subtype_val
    ((Topology.IsEmbedding.subtypeVal.prodMap Topology.IsEmbedding.id).comp
      Topology.IsEmbedding.subtypeVal)

/-- The tangles labelled by the paths over a piece, as tangles with labels there. -/
def toPathLabelSub (U : Set X) :
    Labelled (pathStart (π.restrict U)) ⟶ (labelSub (pathStart π) (pathLabels π U)).toDiagram :=
  mapLabelSub (pathStart π) (pathMap ⟨Subtype.val, continuous_subtype_val⟩ fun _ ↦ rfl)
    (fun _ ↦ rfl) fun z ↦ z.1.1.2

/-- The tangles labelled by the paths over a piece are those with all labels there. -/
theorem isIso_toPathLabelSub (U : Set X) : IsIso (toPathLabelSub π U) :=
  isIso_mapLabelSub _ _ _ _ (isEmbedding_pathMap_val π U)
    fun z hz ↦ ⟨⟨(⟨z.1.1, hz⟩, z.1.2), z.2⟩, rfl⟩

/-- The comparison is natural in the piece. -/
theorem toPathLabelSub_inclusion {U W : Set X} (h : U ⊆ W) :
    Labelled.map (pathMap (π := π.restrict U) (π' := π.restrict W)
        ⟨Set.inclusion h, continuous_inclusion h⟩ fun _ ↦ rfl) (fun _ ↦ rfl) ≫
        toPathLabelSub π W =
      toPathLabelSub π U ≫ Sub.homOfLE (labelSub_mono _ fun _ hz ↦ h hz) :=
  (map_comp_mapLabelSub _ _ _ _ _ _).trans rfl

end TangleGeneral.Labels
