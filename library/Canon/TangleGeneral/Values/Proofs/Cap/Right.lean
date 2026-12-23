import Canon.TangleGeneral.Values.Proofs.Cap.Seam
import Canon.TangleGeneral.Values.Proofs.Mirror.Classes
import Canon.TangleGeneral.Values.Proofs.Pointed.Bottom

/-!
# Universal caps in a plane with adjointable edges, over their right sides

Reading the first direction backwards exchanges the left and right sides of the corner and keeps
universal caps.  So the universal caps of a plane with adjointable edges are determined by their
right sides, and exist over those with idle bottom, as at the left sides.

## Main results

* `TangleGeneral.Values.isWeakEquivalence_capClasses_right`: **universal caps of a plane with
  adjointable edges are determined by their right sides.**
* `TangleGeneral.Values.mem_image_capClasses_right`: **right sides with idle bottom are under a
  universal cap.**
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open CobordismLow.DimensionTwo.DualPart
open CobordismLow.Local (pairCorner cornerLeft)
open CobordismGeneral.Values (componentsImage isWeakEquivalence_componentsLift_image_of_square)
open Canon (mapSpace)

noncomputable section

namespace TangleGeneral.Values

variable {Y : Local.Diagram 2} (hY : IsPlane Y)
  (hadj : ∀ f, IsAdjointable (NUpleSimplicialSpace.cells 1 Y) f)

include hY hadj in
/-- When all edges of a plane are adjointable, so are those of the plane read backwards. -/
theorem isAdjointable_reverse (f : levelPoint (NUpleSimplicialSpace.cells 1 (reverse 0 Y)) 1) :
    IsAdjointable (NUpleSimplicialSpace.cells 1 (reverse 0 Y)) f :=
  (isAdjointable_reverseFirst hY.isSegalSpace_row
    hY.isSegalSpace_column (hY.isCompleteSegalSpace_row _) (hadj f)).map (cellsReverseIso Y).inv

include hadj in
/-- **Universal caps of a plane with adjointable edges are determined by their right sides.** -/
theorem isWeakEquivalence_capClasses_right :
    Canon.IsWeakEquivalence
      (componentsImage (mapSpace.precomp (shapeMap cornerRight_le_pairCorner) Y)
        (capClasses hY)) := by
  have := mapSpace.kanComplex hY.fibrant (X := (shape pairCorner).toDiagram)
  have := mapSpace.kanComplex hY.fibrant (X := (shape cornerRight).toDiagram)
  have := mapSpace.kanComplex hY.reverse.fibrant (X := (shape pairCorner).toDiagram)
  have := mapSpace.kanComplex hY.reverse.fibrant (X := (shape cornerLeft).toDiagram)
  have := isIso_partReading Y flipFaces_pairCorner le_rfl
  have := isIso_partReading Y flipFaces_cornerRight cornerRight_le_pairCorner
  rw [capClasses_eq_preimage_cornerReading hY]
  exact isWeakEquivalence_componentsLift_image_of_square
    (partReading_comp_precomp Y flipFaces_cornerRight flipFaces_pairCorner
      cornerRight_le_pairCorner cornerLeft_le_pairCorner).symm
    (.of_isIso (cornerReading Y)) (.of_isIso (rightReading Y)) _
    (isWeakEquivalence_capClasses_left hY.reverse (isAdjointable_reverse hY hadj))

/-- A right side is under a universal cap when it is under one read backwards. -/
theorem mem_image_capClasses_of_rightReading
    (o : (mapSpace (shape cornerRight).toDiagram Y) _⦋0⦌)
    (h : SSet.π₀.mk ((rightReading Y).app (op ⦋0⦌) o) ∈
      SSet.mapπ₀ (mapSpace.precomp (shapeMap cornerLeft_le_pairCorner) (reverse 0 Y)) ''
        capClasses hY.reverse) :
    SSet.π₀.mk o ∈
      SSet.mapπ₀ (mapSpace.precomp (shapeMap cornerRight_le_pairCorner) Y) '' capClasses hY := by
  have := isIso_partReading Y flipFaces_pairCorner le_rfl
  have := isIso_partReading Y flipFaces_cornerRight cornerRight_le_pairCorner
  obtain ⟨d, hd, e⟩ := h
  obtain ⟨c, rfl⟩ := (Canon.IsWeakEquivalence.of_isIso (cornerReading Y)).bijective_mapπ₀.2 d
  refine ⟨c, (capClasses_eq_preimage_cornerReading hY).symm ▸ hd, ?_⟩
  refine (Canon.IsWeakEquivalence.of_isIso (rightReading Y)).bijective_mapπ₀.1 ?_
  obtain ⟨z, rfl⟩ := SSet.π₀.mk_surjective c
  simp only [SSet.mapπ₀_mk, ← NatTrans.comp_app_apply] at e ⊢
  rwa [← partReading_comp_precomp Y flipFaces_cornerRight flipFaces_pairCorner
    cornerRight_le_pairCorner cornerLeft_le_pairCorner]

include hadj in
/-- **In a plane with adjointable edges right sides with idle bottom are under a universal
cap.** -/
theorem mem_image_capClasses_right (o : (mapSpace (shape cornerRight).toDiagram Y) _⦋0⦌)
    {h : labelledFace bottomFace ∈ cornerRight} (hbottom : IsIdleEdge (faceValue o bottomFace h)) :
    SSet.π₀.mk o ∈
      SSet.mapπ₀ (mapSpace.precomp (shapeMap cornerRight_le_pairCorner) Y) '' capClasses hY := by
  obtain ⟨x, hx⟩ := hbottom
  refine mem_image_capClasses_of_rightReading hY o
    (mem_image_capClasses_left hY.reverse (isAdjointable_reverse hY hadj) _ (x := x) ?_)
  have e : flipMap bottomFace = bottomFace :=
    Quiver.Hom.unop_inj (funext fun i ↦ by fin_cases i <;> decide)
  refine (congrArg SSet.π₀.mk ((faceValue_partReading flipFaces_cornerRight o bottomFace _
    (e.symm ▸ h)).trans (faceValue_congr o e))).trans (hx.trans (congrArg SSet.π₀.mk ?_))
  exact (congrArg (mapPoint (cellsReverseIso Y).inv)
    (congrArg (fun θ : ⦋1⦌ ⟶ ⦋0⦌ ↦ levelMap (W := NUpleSimplicialSpace.cells 1 Y) θ x)
      (by decide : SimplexCategory.σ (0 : Fin 1) =
        SimplexCategory.rev.map (SimplexCategory.σ (0 : Fin 1))))).trans
    (levelMap_mapPoint (cellsReverseIso Y).inv (SimplexCategory.σ (0 : Fin 1)) x).symm

end TangleGeneral.Values
