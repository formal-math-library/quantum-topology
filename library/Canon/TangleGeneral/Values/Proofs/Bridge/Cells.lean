import Canon.CobordismLow.DimensionTwo.Proofs.Universal.ConfigurationPoint
import Canon.TangleGeneral.Values.Proofs.Bridge.Shape

/-!
# Values of maps out of shapes at their faces

A map out of a shape has a value at each of its faces, a point of the target at the multi-index of
the face, natural in the face and unchanged by restriction to a smaller shape.  In the
configuration of a cancelling pair the faces are given by their vertices in the two directions and
the values are points of the cells of the target.

## Main definitions

* `TangleGeneral.Values.faceValue`, `faceEval`: the value at a face, as a point and as a map.
* `TangleGeneral.Values.pairValue`: the value at a face of the configuration of a pair.

## Main results

* `TangleGeneral.Values.map_faceValue`: naturality in the face.
* `TangleGeneral.Values.precomp_shapeMap_faceEval`: restriction keeps the values.
* `TangleGeneral.Values.map_fst_pairValue`, `map_snd_pairValue`: naturality in either direction.
* `TangleGeneral.Values.pairValue_shapeRestrict`: the values agree with those of maps out of
  parts with one label.
-/

open CategoryTheory Simplicial Opposite HigherCat
open Canon (mapSpace)
open CobordismLow.DimensionTwo (DualPart.pairFace)

noncomputable section

namespace TangleGeneral.Values

variable {N : ℕ} {K : Fin N → SimplexCategory} {Y : Local.Diagram N} {s t : Faces K}

section Face

variable (y : (mapSpace (shape s).toDiagram Y) _⦋0⦌)

/-- The value of a map out of a shape at one of its faces. -/
def faceValue {J : (Fin N → SimplexCategory)ᵒᵖ} (f : op K ⟶ J) (h : labelledFace f ∈ s) :
    (Y.obj J) _⦋0⦌ :=
  (y.app J).app (op ⦋0⦌) (⟨f, h⟩, mapSpace.idSimplex (op ⦋0⦌))

/-- The values depend on the faces alone. -/
theorem faceValue_congr {J : (Fin N → SimplexCategory)ᵒᵖ} {f f' : op K ⟶ J} (e : f = f') {h}
    {h'} : faceValue y f h = faceValue y f' h' := by
  subst e
  rfl

/-- The values are natural in the face. -/
theorem map_faceValue {J J' : (Fin N → SimplexCategory)ᵒᵖ} (f : op K ⟶ J) (a : J ⟶ J') {h} :
    (Y.map a).app (op ⦋0⦌) (faceValue y f h) =
      faceValue y (f ≫ a) (s.lower (labelledFace_comp_le f a) h) :=
  (ConcreteCategory.congr_hom (NatTrans.congr_app (y.naturality a) (op ⦋0⦌)) _).symm

end Face

/-- Restriction to a smaller shape keeps the values. -/
theorem faceValue_precomp (hst : s ≤ t) (y : (mapSpace (shape t).toDiagram Y) _⦋0⦌)
    {J : (Fin N → SimplexCategory)ᵒᵖ} (f : op K ⟶ J) (h : labelledFace f ∈ s) :
    faceValue ((mapSpace.precomp (shapeMap hst) Y).app (op ⦋0⦌) y) f h =
      faceValue y f (hst h) :=
  rfl

/-- A face of a shape, as a map of the diagram that its multi-index corepresents. -/
def faceMap {J : (Fin N → SimplexCategory)ᵒᵖ} (f : op K ⟶ J) (h : labelledFace f ∈ s) :
    Canon.mapSpace.corep J ⟶ (shape s).toDiagram where
  app J' :=
    { app := fun _ ↦ ↾fun g ↦ ⟨f ≫ g, s.lower (labelledFace_comp_le f g) h⟩
      naturality := fun _ _ _ ↦ rfl }
  naturality J₁ J₂ a := by
    ext l g
    exact Subtype.ext (Category.assoc f g a).symm

/-- Restriction to a face, read at its multi-index. -/
def faceEval {J : (Fin N → SimplexCategory)ᵒᵖ} (f : op K ⟶ J) (h : labelledFace f ∈ s) :
    mapSpace (shape s).toDiagram Y ⟶ Y.obj J :=
  mapSpace.precomp (faceMap f h) Y ≫ (mapSpace.evalCorep J Y).hom

/-- On vertices restriction to a face is the value there. -/
theorem faceEval_app_zero {J : (Fin N → SimplexCategory)ᵒᵖ} (f : op K ⟶ J)
    (h : labelledFace f ∈ s) (y : (mapSpace (shape s).toDiagram Y) _⦋0⦌) :
    (faceEval f h).app (op ⦋0⦌) y = faceValue y f h :=
  congrArg (fun g ↦ (y.app J).app (op ⦋0⦌) (g, mapSpace.idSimplex (op ⦋0⦌)))
    (Subtype.ext (Category.comp_id f))

/-- Restriction to a smaller shape keeps the restrictions to faces. -/
theorem precomp_shapeMap_faceEval (hst : s ≤ t) {J : (Fin N → SimplexCategory)ᵒᵖ}
    (f : op K ⟶ J) (h : labelledFace f ∈ s) :
    mapSpace.precomp (shapeMap hst) Y ≫ faceEval f h = faceEval f (hst h) :=
  rfl

section Pair

variable {Y : Local.Diagram 2} {s : Faces CobordismLow.Local.pairIndex}
  (y : (mapSpace (shape s).toDiagram Y) _⦋0⦌)

/-- The face of the configuration with given vertices in the two directions, without labels. -/
def pairMap {a b : ℕ} (α : ⦋a⦌ ⟶ ⦋3⦌) (β : ⦋b⦌ ⟶ ⦋2⦌) :
    op CobordismLow.Local.pairIndex ⟶ op (CobordismLow.DimensionTwo.DualPart.cellIndex a b) :=
  Quiver.Hom.op fun i ↦ match i with
    | 0 => α
    | 1 => β

/-- The value of a map out of part of the configuration at one of its faces. -/
def pairValue {a b : ℕ} (α : ⦋a⦌ ⟶ ⦋3⦌) (β : ⦋b⦌ ⟶ ⦋2⦌)
    (h : CobordismLow.Local.face
      (d := CobordismLow.Local.Index.mk 1 (CobordismLow.DimensionTwo.DualPart.cellIndex a b))
        (DualPart.pairFace α β) ∈ s) :
    (((NUpleSimplicialSpace.cells 1 Y) _⦋a⦌) _⦋b⦌) _⦋0⦌ :=
  faceValue y (pairMap α β) h

/-- The values depend on the vertices alone. -/
theorem pairValue_congr {a b : ℕ} {α α' : ⦋a⦌ ⟶ ⦋3⦌} {β β' : ⦋b⦌ ⟶ ⦋2⦌} (eα : α = α')
    (eβ : β = β') {h} {h'} : pairValue y α β h = pairValue y α' β' h' := by
  subst eα eβ
  rfl

/-- The values are natural in the vertices. -/
theorem map_pairValue {a b a' b' : ℕ} {α : ⦋a⦌ ⟶ ⦋3⦌} {β : ⦋b⦌ ⟶ ⦋2⦌} (θ : ⦋a'⦌ ⟶ ⦋a⦌)
    (θ' : ⦋b'⦌ ⟶ ⦋b⦌) {h} {h'} :
    (Y.map ((cellIndexFunctor 1 2).map
      ((θ, θ') : ((⦋a'⦌, ⦋b'⦌) : SimplexCategory × SimplexCategory) ⟶ (⦋a⦌, ⦋b⦌))).op).app
        (op ⦋0⦌) (pairValue y α β h) = pairValue y (θ ≫ α) (θ' ≫ β) h' :=
  (map_faceValue y _ _).trans (faceValue_congr y
    (congrArg Quiver.Hom.op (funext fun i ↦ by fin_cases i <;> rfl)))

/-- Values of faces in the first direction. -/
theorem map_fst_pairValue {a a' b : ℕ} {α : ⦋a⦌ ⟶ ⦋3⦌} {β : ⦋b⦌ ⟶ ⦋2⦌} (θ : ⦋a'⦌ ⟶ ⦋a⦌)
    {h} {h'} :
    (((NUpleSimplicialSpace.cells 1 Y).map θ.op).app (op ⦋b⦌)).app (op ⦋0⦌)
        (pairValue y α β h) = pairValue y (θ ≫ α) β h' :=
  (map_pairValue (h := h) (h' := by rwa [Category.id_comp]) y θ (𝟙 ⦋b⦌)).trans
    (pairValue_congr y rfl (Category.id_comp β))

/-- Values of faces in the second direction. -/
theorem map_snd_pairValue {a b b' : ℕ} {α : ⦋a⦌ ⟶ ⦋3⦌} {β : ⦋b⦌ ⟶ ⦋2⦌} (θ' : ⦋b'⦌ ⟶ ⦋b⦌)
    {h} {h'} :
    (((NUpleSimplicialSpace.cells 1 Y).obj (op ⦋a⦌)).map θ'.op).app (op ⦋0⦌)
        (pairValue y α β h) = pairValue y α (θ' ≫ β) h' :=
  (map_pairValue (h := h) (h' := by rwa [Category.id_comp]) y (𝟙 ⦋a⦌) θ').trans
    (pairValue_congr y (Category.id_comp α) rfl)

end Pair

section Label

/-- The restriction to a shape has the values of the map out of the part. -/
theorem pairValue_shapeRestrict {Z : CobordismLow.Local.Diagram 2}
    {s : Faces CobordismLow.Local.pairIndex}
    (y : (mapSpace (CobordismLow.Local.part s).toDiagram Z) _⦋0⦌) {a b : ℕ} (α : ⦋a⦌ ⟶ ⦋3⦌)
    (β : ⦋b⦌ ⟶ ⦋2⦌) (h) :
    pairValue ((shapeRestrict s Z).app (op ⦋0⦌) y) α β h =
      CobordismLow.DimensionTwo.DualPart.cellValue y α β h :=
  rfl

end Label

end TangleGeneral.Values
