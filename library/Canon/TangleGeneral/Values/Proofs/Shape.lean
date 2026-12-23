import Canon.CobordismLow.Structured.Proofs.Local.Corepresentable
import Canon.TangleGeneral.Local.Proofs.Subdiagram

/-!
# Shapes of cells without labels

The configurations of caps and cancelling pairs are given by downward closed sets of faces with
one label.  Reading such a set at faces with that label gives a subdiagram of the diagram
corepresented by the multi-index alone, so that a map out of it into a diagram of spaces is read
at the same faces.

## Main definitions

* `TangleGeneral.Values.Faces K`: the sets of faces.
* `TangleGeneral.Values.shape s`, `shapeMap`: the subdiagram of a set of faces, with the
  inclusions.
-/

open CategoryTheory Simplicial Opposite

noncomputable section

namespace TangleGeneral.Values

variable {N : ℕ} {K : Fin N → SimplexCategory}

/-- Downward closed sets of faces of a multi-index with one label. -/
abbrev Faces (K : Fin N → SimplexCategory) : Type :=
  LowerSet (CobordismLow.Local.Face 1 K)

/-- The face, with its label, of a map out of a multi-index. -/
def labelledFace {J : (Fin N → SimplexCategory)ᵒᵖ} (f : op K ⟶ J) : CobordismLow.Local.Face 1 K :=
  CobordismLow.Local.face (d := CobordismLow.Local.Index.mk 1 J.unop)
    (CobordismLow.Local.vertexIndex 1 f.unop)

/-- The face of a composite is below that of the first map. -/
theorem labelledFace_comp_le {J J' : (Fin N → SimplexCategory)ᵒᵖ} (f : op K ⟶ J) (a : J ⟶ J') :
    labelledFace (f ≫ a) ≤ labelledFace f := by
  have e : CobordismLow.Local.vertexIndex 1 (f ≫ a).unop =
      CobordismLow.Local.vertexIndex 1 f.unop ≫
        CobordismLow.Local.vertexIndex 1 (k := J.unop) (k' := J'.unop) a.unop :=
    (CobordismLow.Local.vertexIndex_comp 1 _ _).symm
  exact (congrArg _ e).trans_le (CobordismLow.Local.face_comp_le _ _)

/-- The subdiagram of a corepresented diagram cut out by a set of faces with one label. -/
def shape (s : Faces K) : Local.Sub (Canon.mapSpace.corep (op K)) :=
  Local.Sub.ofMem (fun {_ _} f ↦ labelledFace f ∈ s) (fun _ _ h ↦ h)
    fun a _ z h ↦ s.lower (labelledFace_comp_le z a) h

/-- Larger sets of faces give larger shapes. -/
theorem shape_mono {s t : Faces K} (h : s ≤ t) : shape s ≤ shape t :=
  fun _ _ _ hf ↦ h hf

/-- The inclusion of two shapes. -/
abbrev shapeMap {s t : Faces K} (h : s ≤ t) : (shape s).toDiagram ⟶ (shape t).toDiagram :=
  Local.Sub.homOfLE (shape_mono h)

end TangleGeneral.Values
