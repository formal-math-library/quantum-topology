import Canon.CobordismGeneral.Values.Proofs.CapShapes.Sides
import Canon.TangleGeneral.Values.Proofs.BaseStep.LongEdge

/-!
# The sides of a cap in a plane

The sides of the corner are the left sides and the right short edge, so the spaces of maps out of
them are pullbacks.

## Main definitions

* `TangleGeneral.Values.rightEdge`: the right short edge of the corner with its faces.

## Main results

* `TangleGeneral.Values.cornerLeft_sup_rightEdge`
* `TangleGeneral.Values.isPullback_cornerSides`
-/

open CategoryTheory Simplicial Opposite Limits
open CobordismLow.Local (pairIndex cornerLeft cornerLeft_le cornerSides embFace topFace)
open CobordismLow.Slices (edgeIndex edgeVertices embFace_edgeVertices_mem)
open Canon (mapSpace)

noncomputable section

namespace TangleGeneral.Values

/-- **The right short edge of the corner**, with all its faces. -/
def rightEdge : Faces pairIndex :=
  LowerSet.Iic (embFace edgeVertices (Function.Embedding.refl (Fin 1)) (topFace 1 edgeIndex))

/-- The right short edge lies in the sides. -/
theorem rightEdge_le : rightEdge ≤ cornerSides :=
  fun _ hG ↦ cornerSides.lower hG (embFace_edgeVertices_mem _)

/-- The sides are the left sides and the right short edge. -/
theorem cornerLeft_sup_rightEdge : cornerLeft ⊔ rightEdge = cornerSides :=
  le_antisymm (sup_le cornerLeft_le rightEdge_le) fun _ hG ↦
    CobordismGeneral.Values.cornerSides_cover hG

/-- Maps out of two shapes which agree on their meet are maps out of their union. -/
theorem isPullback_precomp_shapeMap {N : ℕ} {K : Fin N → SimplexCategory} {s t u : Faces K}
    (h : s ⊔ t = u) (hs : s ≤ u) (ht : t ≤ u) (Y : Local.Diagram N) :
    IsPullback (mapSpace.precomp (shapeMap hs) Y) (mapSpace.precomp (shapeMap ht) Y)
      (mapSpace.precomp (shapeMap (inf_le_left : s ⊓ t ≤ s)) Y)
      (mapSpace.precomp (shapeMap (inf_le_right : s ⊓ t ≤ t)) Y) := by
  subst h
  exact Canon.mapSpace.isPullback_precomp (isPushout_shape_sup s t) Y

/-- **Maps out of the sides are pairs of left sides and right short edges over their ends.** -/
theorem isPullback_cornerSides (Y : Local.Diagram 2) :
    IsPullback (mapSpace.precomp (shapeMap cornerLeft_le) Y)
      (mapSpace.precomp (shapeMap rightEdge_le) Y)
      (mapSpace.precomp (shapeMap (inf_le_left : cornerLeft ⊓ rightEdge ≤ cornerLeft)) Y)
      (mapSpace.precomp (shapeMap (inf_le_right : cornerLeft ⊓ rightEdge ≤ rightEdge)) Y) :=
  isPullback_precomp_shapeMap cornerLeft_sup_rightEdge _ _ Y

end TangleGeneral.Values
