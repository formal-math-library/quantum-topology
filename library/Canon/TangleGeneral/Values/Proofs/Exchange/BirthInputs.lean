import Canon.TangleGeneral.Values.Proofs.Exchange.SolidStep
import Canon.TangleGeneral.Values.Proofs.Forced.Counits
import Canon.TangleGeneral.Values.Proofs.Forced.Members

/-!
# The inputs of an exchange from births

A birth and a mirrored birth with one corner in a diagram of two directions force, under a map to
the edge plane of a solid with adjoints, the counits of the first handle of an exchange.

## Main results

* `TangleGeneral.Values.IsSolid.counits_of_births`: **the counits of the first handle.**
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open CobordismLow.DimensionTwo.DualPart (imageAt)
open CobordismGeneral.Exchange (tripleCells chainFibre edgeShape pairShape chainForget Objects)
open CobordismGeneral.Values (mirrorRegion)
open Canon (mapSpace)

noncomputable section

namespace TangleGeneral.Values

variable {X : Local.Diagram 2} {w : (shape CobordismLow.Local.pairRegion).toDiagram ⟶ X}
  {w' : (shape mirrorRegion).toDiagram ⟶ X} {Z : Local.Diagram 3}

/-- **The counits of a handle**: the boxes outside the corners of two births, mapped to the edge
plane. -/
theorem IsSolid.counits_of_births (hZ : IsSolid Z) (hA : AdmitsAdjoints 2 Z)
    (φ : X ⟶ edgePlane Z) (h : IsBirth w) (h' : IsMirroredBirth w')
    (e : SSet.π₀.mk (mapSpace.ofHom (shiftedCorner ≫ w')) =
      SSet.π₀.mk (regionCorner (mapSpace.ofHom w))) :
    IsCounitUpperLeft hZ.isPlane_edgePlane (mapSpace.ofHom (w ≫ φ)) ∧
      IsCounitUpperRight hZ.isPlane_edgePlane (mapSpace.ofHom (w' ≫ φ)) := by
  refine forced_counits hZ.isPlane_edgePlane (hZ.isAdjointable_edgePlane hA)
    (h.isZigzag φ hZ.isPlane_edgePlane) (h'.isMirroredZigzag φ hZ.isPlane_edgePlane) ?_
  simp only [regionCorner, oldData, toCorner, mapSpace.precomp_ofHom, ← Category.assoc] at e ⊢
  exact Canon.mapSpace.π₀_mk_ofHom_comp_right e φ

end TangleGeneral.Values
