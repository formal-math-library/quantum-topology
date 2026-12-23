import Canon.CobordismGeneral.Values.Proofs.Forced.MirroredRegion
import Canon.TangleGeneral.Values.Proofs.Shape

/-!
# The corner inside the mirrored configuration, without labels

The shift of the cuts which carries the corner of a configuration into the mirrored one is a map
of the shapes of the two sets of faces.

## Main definitions

* `TangleGeneral.Values.shiftedCorner`: the corner inside the mirrored configuration.
-/

open CategoryTheory Simplicial Opposite

noncomputable section

namespace TangleGeneral.Values

open CobordismGeneral.Values (mirrorRegion shiftVertices shiftIndex face_shiftIndex_comp_mem)

/-- A shifted face of the corner lies in the mirrored configuration. -/
theorem labelledFace_shiftVertices_comp_mem {J : (Fin 2 → SimplexCategory)ᵒᵖ}
    (f : op CobordismLow.Local.pairIndex ⟶ J)
    (h : labelledFace f ∈ CobordismLow.Local.pairCorner) :
    labelledFace (shiftVertices.op ≫ f) ∈ mirrorRegion := by
  have e : CobordismLow.Local.vertexIndex 1 (shiftVertices.op ≫ f).unop =
      shiftIndex ≫ CobordismLow.Local.vertexIndex 1 (k := CobordismLow.Local.pairIndex)
        (k' := J.unop) f.unop :=
    (CobordismLow.Local.vertexIndex_comp 1 shiftVertices f.unop).symm
  change CobordismLow.Local.face (d := CobordismLow.Local.Index.mk 1 J.unop)
    (CobordismLow.Local.vertexIndex 1 (shiftVertices.op ≫ f).unop) ∈ mirrorRegion
  rw [e]
  exact face_shiftIndex_comp_mem _ h

/-- **The corner inside the mirrored configuration**, along the shift of the cuts. -/
def shiftedCorner : (shape CobordismLow.Local.pairCorner).toDiagram ⟶
    (shape mirrorRegion).toDiagram :=
  Local.Sub.lift ((shape CobordismLow.Local.pairCorner).ι ≫
      Canon.mapSpace.corepMap shiftVertices.op) _
    fun z ↦ labelledFace_shiftVertices_comp_mem _ z.2

end TangleGeneral.Values

end
