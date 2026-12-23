import Canon.CobordismGeneral.Values.Proofs.Exchange.Inputs.Units
import Canon.TangleGeneral.Values.Proofs.CapGood.Solid
import Canon.TangleGeneral.Values.Proofs.Exchange.Configurations
import Canon.TangleGeneral.Values.Proofs.PlaneAdjoints

/-!
# The units before the handles of an exchange in a solid

The cells at the last index zero of a solid are those of its bottom plane, in which only the
second direction is complete.  A universal cap there whose box and top are those of a 1-morphism
out of the empty word and of a pin over its composite gives that 1-morphism zigzags, as the units
before the handles of an exchange have.

## Main results

* `TangleGeneral.Values.IsSolid.exists_zigzags_of_isUnitSquare`
* `TangleGeneral.Values.IsSolid.exists_zigzags_of_isUniversalCap`: **universal caps give units.**
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open CobordismLow.DimensionTwo.DualPart
open CobordismGeneral.Exchange (tripleCells Objects WordPoints IsAlternating edgeShape pairShape
  chainFibre isTripleSegal_tripleCells isCompleteSegalSpace_chainFibre_row planeBox planeTriangle)
open CobordismGeneral.Values (isSegalSpace_plane_row isSegalSpace_plane_column)
open Canon (mapSpace)

noncomputable section

namespace TangleGeneral.Values

namespace IsSolid

variable {Y : Local.Diagram 3} (hY : IsSolid Y)

include hY in
/-- Over a point of the first direction the cells at the last index zero restrict by trivial
fibrations. -/
theorem rlp_plane_map_zero (i : Fin 2) :
    (MorphismProperty.monomorphisms SSet.{0}).rlp
      ((CobordismGeneral.Values.plane (tripleCells Y) _⦋0⦌).map
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op) :=
  have : Mono (SimplexCategory.const ⦋0⦌ ⦋1⦌ i) :=
    SimplexCategory.mono_iff_injective.2 (Function.injective_of_subsingleton (α := Fin 1) _)
  rlp_map_pointIndexMap hY.fibrant hY.segal (SimplexCategory.const ⦋0⦌ ⦋1⦌ i) (𝟙 ⦋0⦌)

include hY in
/-- The cells at the last index zero are complete in the second direction. -/
theorem isCompleteSegalSpace_plane (k : SimplexCategoryᵒᵖ) :
    IsCompleteSegalSpace ((CobordismGeneral.Values.plane (tripleCells Y)).obj k) :=
  IsCompleteSegalSpace.of_iso ((bottomCells Y).app k)
    (CobordismGeneral.DualPart.isCompleteSegalSpace_cells_row (by omega)
      hY.isPlane_bottomPlane.complete k)

include hY in
/-- The edges at the last index zero are adjointable when the 1-morphisms of the solid have
adjoints. -/
theorem isAdjointable_plane (hA : AdmitsAdjoints 1 Y)
    (e : levelPoint (CobordismGeneral.Values.plane (tripleCells Y)) 1) :
    IsAdjointable (CobordismGeneral.Values.plane (tripleCells Y)) e :=
  have he : mapPoint (bottomCells Y).hom (mapPoint (bottomCells Y).inv e) = e :=
    congrArg (fun s => mapPoint s e) (bottomCells Y).inv_hom_id
  he ▸ (isAdjointable_of_admitsAdjoints (admitsAdjoints_truncation Nat.one_lt_two hA)
    hY.isPlane_bottomPlane.complete (mapPoint (bottomCells Y).inv e)).map (bottomCells Y).hom

variable {mark : Bool → Objects (tripleCells Y)} (T : WordPoints (tripleCells Y) mark) {x y : Bool}
  (hf : IsAlternating x y 1) (hh : IsAlternating y x 1)
  {u : (T.wordSystem (isTripleSegal_tripleCells hY.segal.1)).empty x ⟶
    (T.wordSystem (isTripleSegal_tripleCells hY.segal.1)).loop hf hh}
  {q : levelPoint (pinned ((chainFibre (tripleCells Y)).obj
    (pairShape (isTripleSegal_tripleCells hY.segal.1) (mark x) (mark y) (mark x)).shape)) 0}

/-- **A unit square at the last index zero gives zigzags.** -/
theorem exists_zigzags_of_isUnitSquare (hA : AdmitsAdjoints 1 Y)
    (hm : markOf (pinnedMark _) q =
      ((T.wordSystem (isTripleSegal_tripleCells hY.segal.1)).pair hf hh
        (rfl : 1 + 1 = 2)).pair.mark)
    (hq : mapPoint (pinnedMap ((chainFibre (tripleCells Y)).map
        (pairShape (isTripleSegal_tripleCells hY.segal.1) (mark x) (mark y) (mark x)).compMap)) q =
      levelMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ (1 : Fin 2)) u.edge)
    (hU : IsUnitSquare (isSegalSpace_plane_row (isTripleSegal_tripleCells hY.segal.1))
      (isSegalSpace_plane_column (isTripleSegal_tripleCells hY.segal.1)) (planeBox u.edge)
      (planeTriangle (isTripleSegal_tripleCells hY.segal.1) q)) :
    ∃ v₀, Nonempty
      ((T.wordSystem (isTripleSegal_tripleCells hY.segal.1)).Zigzags hf hh u v₀) :=
  T.exists_zigzags_of_isUnitSquare (isTripleSegal_tripleCells hY.segal.1) hf hh
    hY.rlp_plane_map_zero (hY.isCompleteSegalSpace_plane _) (hY.isCompleteSegalSpace_plane _) q
    hm hq (hY.isAdjointable_plane hA _) hU
    (isCompleteSegalSpace_chainFibre_row hY.isCompleteSegalSpace_tripleRow)

/-- **Universal caps give units.** A corner of the bottom plane in the component of a universal
cap, with the box and the top of the 1-morphism and the pin, gives zigzags. -/
theorem exists_zigzags_of_isUniversalCap (hA : AdmitsAdjoints 1 Y)
    (hm : markOf (pinnedMark _) q =
      ((T.wordSystem (isTripleSegal_tripleCells hY.segal.1)).pair hf hh
        (rfl : 1 + 1 = 2)).pair.mark)
    (hq : mapPoint (pinnedMap ((chainFibre (tripleCells Y)).map
        (pairShape (isTripleSegal_tripleCells hY.segal.1) (mark x) (mark y) (mark x)).compMap)) q =
      levelMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ (1 : Fin 2)) u.edge)
    {c : (mapSpace (shape CobordismLow.Local.pairCorner).toDiagram (bottomPlane Y)) _⦋0⦌}
    (hbox : imageAt (bottomCells Y).inv (planeBox u.edge) = capBox c)
    (htop : mapPoint (bottomCells Y).inv
      (planeTriangle (isTripleSegal_tripleCells hY.segal.1) q) = capTop c)
    (hc : SSet.π₀.mk c ∈ capClasses hY.isPlane_bottomPlane) :
    ∃ v₀, Nonempty
      ((T.wordSystem (isTripleSegal_tripleCells hY.segal.1)).Zigzags hf hh u v₀) := by
  refine hY.exists_zigzags_of_isUnitSquare T hf hh hA hm hq ?_
  have h := IsUnitSquare.map (mk_mem_capClasses_iff.1 hc)
    (bottomCells Y).hom (isSegalSpace_plane_row (isTripleSegal_tripleCells hY.segal.1))
    (isSegalSpace_plane_column (isTripleSegal_tripleCells hY.segal.1))
  rw [← hbox, ← htop] at h
  convert h using 1
  · exact (congrArg (fun s => imageAt s (planeBox u.edge)) (bottomCells Y).inv_hom_id).symm
  · exact (congrArg (fun s => mapPoint s
      (planeTriangle (isTripleSegal_tripleCells hY.segal.1) q)) (bottomCells Y).inv_hom_id).symm

end IsSolid

end TangleGeneral.Values
