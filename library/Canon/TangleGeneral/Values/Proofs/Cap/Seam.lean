import Canon.TangleGeneral.Values.Proofs.Cap.Existence
import Canon.TangleGeneral.Values.Proofs.Cap.Left
import Canon.TangleGeneral.Values.Proofs.Seam.Caps.Idle
import Canon.TangleGeneral.Values.Proofs.Seam.Completion

/-!
# Universal caps in a plane with adjointable edges

A plane with adjointable edges has a seam into a complete one whose edges are adjointable too.  So
its universal caps are determined by their left sides, and every map out of the left sides with
idle bottom is under one.

## Main results

* `TangleGeneral.Values.isWeakEquivalence_capClasses_left`: **universal caps of a plane with
  adjointable edges are determined by their left sides.**
* `TangleGeneral.Values.mem_image_capClasses_left`: **left sides with idle bottom are under a
  universal cap.**
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open CobordismLow.DimensionTwo.DualPart (IsAdjointable bottom_mem_cornerLeft)
open CobordismLow.Local (pairCorner cornerLeft)
open CobordismGeneral.Values (componentsImage)
open Canon (mapSpace)

noncomputable section

namespace TangleGeneral.Values

variable {Y : Local.Diagram 2}

/-- The bottom of the corner is a face of the left sides. -/
theorem bottomFace_mem_cornerLeft : labelledFace bottomFace ∈ cornerLeft := by
  have e : SimplexCategory.const ⦋0⦌ ⦋2⦌ 0 =
      SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 ≫ SimplexCategory.δ (2 : Fin 3) := by decide
  rw [bottomFace, e]
  exact bottom_mem_cornerLeft

/-- **Universal caps of a plane with adjointable edges are determined by their left sides.** -/
theorem isWeakEquivalence_capClasses_left (hY : IsPlane Y)
    (hadj : ∀ f, IsAdjointable (NUpleSimplicialSpace.cells 1 Y) f) :
    Canon.IsWeakEquivalence (componentsImage
      (mapSpace.precomp (shapeMap cornerLeft_le_pairCorner) Y) (capClasses hY)) := by
  obtain ⟨Z, c, hZ, hZc, hc, hi⟩ := exists_seam hY
  have hZp : IsPlane Z := ⟨hZ, hZc.1, hZc.2.2 1⟩
  exact hc.isWeakEquivalence_componentsImage_capClasses hY hZp
    (fun _ _ ↦ hc.forall_isAdjointable hi hadj _) cornerLeft_le_pairCorner
    (fun _ hG h ↦ mem_cornerLeft_of_card_eq_one hG h) bottomFace_mem_cornerLeft
    (isWeakEquivalence_componentsImage_capClasses hZp hZc (hc.forall_isAdjointable hi hadj))

/-- **In a plane with adjointable edges left sides with idle bottom are under a universal cap.** -/
theorem mem_image_capClasses_left (hY : IsPlane Y)
    (hadj : ∀ f, IsAdjointable (NUpleSimplicialSpace.cells 1 Y) f)
    (o : (mapSpace (shape cornerLeft).toDiagram Y) _⦋0⦌)
    {x : levelPoint (NUpleSimplicialSpace.cells 1 Y) 0}
    (hbottom : SSet.π₀.mk (leftSidesBottom o) =
      SSet.π₀.mk (Bridge.levelMap (SimplexCategory.σ (0 : Fin 1)) x)) :
    SSet.π₀.mk o ∈
      SSet.mapπ₀ (mapSpace.precomp (shapeMap cornerLeft_le_pairCorner) Y) '' capClasses hY := by
  obtain ⟨Z, c, hZ, hZc, hc, hi⟩ := exists_seam hY
  have hZp : IsPlane Z := ⟨hZ, hZc.1, hZc.2.2 1⟩
  refine hc.mem_image_capClasses hY hZp (fun _ _ ↦ hc.forall_isAdjointable hi hadj _)
    cornerLeft_le_pairCorner (fun _ hG h ↦ mem_cornerLeft_of_card_eq_one hG h)
    bottomFace_mem_cornerLeft
    ⟨x, ((SSet.mapπ₀_mk _ o).trans (congrArg SSet.π₀.mk (faceEval_app_zero _ _ o))).trans hbottom⟩
    ?_
  rw [SSet.mapπ₀_mk]
  refine mem_image_capClasses hZp hZc _ (x := mapPoint (cellsMap 1 c) x) ?_
    (hc.forall_isAdjointable hi hadj _)
  exact (π₀_mk_app_eq (((cellsMap 1 c).app (op ⦋1⦌)).app (op ⦋0⦌)) hbottom).trans
    (congrArg SSet.π₀.mk (levelMap_mapPoint _ _ x).symm)

end TangleGeneral.Values
