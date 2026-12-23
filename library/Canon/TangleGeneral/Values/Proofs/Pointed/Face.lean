import Canon.TangleGeneral.Values.Proofs.Bridge.Cells
import Canon.TangleGeneral.Values.Proofs.Pointed.Caps

/-!
# Based maps out of a shape with one further face

When a shape is a smaller one with one further face attached, maps out of it that are constant at an
object on the smaller one are the maps out of this face that are constant there on the part of the
face in the smaller shape.

## Main definitions

* `TangleGeneral.Values.faceTrace`: the part of a face in a shape.
* `TangleGeneral.Values.basedFace`: the based maps out of a face.
* `TangleGeneral.Values.basedFaceEval`: restriction of based maps to the face.

## Main results

* `TangleGeneral.Values.isIso_basedFaceEval`: **based maps are based maps out of the further face.**
-/

open CategoryTheory Simplicial Opposite Limits HigherCat
open Canon (mapSpace)

noncomputable section

namespace TangleGeneral.Values

variable {N : ℕ} {K : Fin N → SimplexCategory}

/-- Restriction keeps constant maps. -/
theorem precomp_constVertex {A B Y : Local.Diagram N} (g : A ⟶ B)
    (y : NUpleSimplicialSpace.Obj Y) :
    (mapSpace.precomp g Y).app (op ⦋0⦌) (constVertex B y) = constVertex A y := by
  rw [constVertex, mapSpace.precomp_ofHom, NUpleSimplicialSpace.comp_constAt]
  rfl

variable {b s : Faces K} {J : (Fin N → SimplexCategory)ᵒᵖ}

/-- The part of a face that lies in a shape. -/
abbrev faceTrace (b : Faces K) (f : op K ⟶ J) (h : labelledFace f ∈ s) :
    Local.Sub (Canon.mapSpace.corep J) :=
  Local.Sub.preimage (faceMap f h ≫ (shape s).ι) (shape b)

/-- The part of a face in a shape, as a map into the shape. -/
abbrev faceTraceMap (b : Faces K) (f : op K ⟶ J) (h : labelledFace f ∈ s) :
    (faceTrace b f h).toDiagram ⟶ (shape b).toDiagram :=
  Local.Sub.lift ((faceTrace b f h).ι ≫ faceMap f h ≫ (shape s).ι) (shape b) fun z ↦ z.2

variable (Y : Local.Diagram N) (y : NUpleSimplicialSpace.Obj Y)

/-- Maps out of a face which are constant at an object on its part in a shape. -/
abbrev basedFace (b : Faces K) (f : op K ⟶ J) (h : labelledFace f ∈ s) : SSet.{0} :=
  pullback (mapSpace.precomp (faceTrace b f h).ι Y)
    (SSet.const (constVertex (faceTrace b f h).toDiagram y) : Δ[0] ⟶ _)

/-- Restriction of based maps to a face. -/
abbrev basedFaceEval (hbs : b ≤ s) (f : op K ⟶ J) (h : labelledFace f ∈ s) :
    basedMaps hbs Y y ⟶ basedFace Y y b f h :=
  pullback.map _ _ _ _ (mapSpace.precomp (faceMap f h) Y) (𝟙 _)
    (mapSpace.precomp (faceTraceMap b f h) Y)
    (by
      rw [← Canon.mapSpace.precomp_comp, ← Canon.mapSpace.precomp_comp]
      rfl)
    (by rw [SSet.const_comp, precomp_constVertex, Category.id_comp])

/-- **Based maps are based maps out of the further face**, when the shape is the smaller one with
this face attached. -/
theorem isIso_basedFaceEval (hbs : b ≤ s) (f : op K ⟶ J) (h : labelledFace f ∈ s)
    (hcover : ∀ {J' : (Fin N → SimplexCategory)ᵒᵖ} (g : op K ⟶ J'), labelledFace g ∈ s →
      labelledFace g ∈ b ∨ ∃ a : J ⟶ J', f ≫ a = g)
    (hinj : ∀ {J' : (Fin N → SimplexCategory)ᵒᵖ} (a a' : J ⟶ J'), f ≫ a = f ≫ a' → a = a') :
    IsIso (basedFaceEval Y y hbs f h) := by
  have sq := Local.Sub.isPushout_attach (faceMap f h ≫ (shape s).ι) (shape_mono hbs)
    (fun z ↦ s.lower (labelledFace_comp_le f z) h)
    (fun z hz ↦ (hcover z hz).imp id fun ⟨a, ha⟩ ↦ ⟨a, ha⟩)
    fun a a' _ _ e ↦ hinj a a' e
  have pb := (IsPullback.of_hasPullback (mapSpace.precomp (shapeMap hbs) Y)
    (SSet.const (constVertex (shape b).toDiagram y) : Δ[0] ⟶ _)).paste_horiz
      (Canon.mapSpace.isPullback_precomp sq Y).flip
  rw [SSet.const_comp, precomp_constVertex] at pb
  rw [show basedFaceEval Y y hbs f h = pb.isoPullback.hom from pullback.hom_ext
    ((pullback.lift_fst _ _ _).trans pb.isoPullback_hom_fst.symm)
    ((pullback.lift_snd _ _ _).trans ((Category.comp_id _).trans pb.isoPullback_hom_snd.symm))]
  infer_instance

end TangleGeneral.Values
