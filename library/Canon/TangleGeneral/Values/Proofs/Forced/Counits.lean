import Canon.CobordismGeneral.Values.Proofs.Forced.CounitSquares
import Canon.TangleGeneral.Values.Proofs.Forced.Units

/-!
# Two mirrored zigzags force counits in a plane

The critical boxes outside the corners of two mirrored zigzags with one corner, the upper left one
of the zigzag and the upper right one of the mirrored zigzag, carry counits.  For a handle of
index one above the number of negative vectors these are the counits of the exchange.

## Main definitions

* `TangleGeneral.Values.IsCounitUpperLeft`, `IsCounitUpperRight`: counits on the two boxes.

## Main results

* `TangleGeneral.Values.forced_counits`: **the counits forced by two mirrored zigzags.**
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open CobordismLow.DimensionTwo (DualPart.pairFace)
open CobordismLow.DimensionTwo.DualPart
open CobordismGeneral.Values (mirrorRegion pairFace_mem_mirror IsCounitSquare
  isCounitSquare_of_twoSlabs isCounitSquare_of_mirroredSlabs)
open Canon (mapSpace)

noncomputable section

namespace TangleGeneral.Values

variable {Y : Local.Diagram 2} (hY : IsPlane Y)

/-- The upper left box of a map out of the configuration carries a counit. -/
def IsCounitUpperLeft (y : (mapSpace (shape CobordismLow.Local.pairRegion).toDiagram Y) _⦋0⦌) :
    Prop :=
  IsCounitSquare hY.isSegalSpace_row hY.isSegalSpace_column
    (pairValue y (SimplexCategory.mkOfLe (n := 3) 0 2 (by decide)) (SimplexCategory.δ (0 : Fin 3))
      (pairFace_mem (by decide) (by decide)))
    (pairValue y (SimplexCategory.mkOfLeComp (n := 3) 0 1 2 (by decide) (by decide))
      (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1) (pairFace_mem (by decide) (by decide)))

/-- The upper right box of a map out of the mirrored configuration carries a counit. -/
def IsCounitUpperRight (y : (mapSpace (shape mirrorRegion).toDiagram Y) _⦋0⦌) : Prop :=
  IsCounitSquare hY.isSegalSpace_row hY.isSegalSpace_column
    (pairValue y (SimplexCategory.mkOfLe (n := 3) 1 3 (by decide)) (SimplexCategory.δ (0 : Fin 3))
      (pairFace_mem_mirror (by decide) (by decide)))
    (pairValue y (SimplexCategory.mkOfLeComp (n := 3) 1 2 3 (by decide) (by decide))
      (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1) (pairFace_mem_mirror (by decide) (by decide)))

variable {hY}

/-- **The upper left box of a zigzag carries a counit** when its corner is a surjective cap. -/
theorem IsZigzag.isCounitUpperLeft
    {y : (mapSpace (shape CobordismLow.Local.pairRegion).toDiagram Y) _⦋0⦌} (h : IsZigzag y)
    (hadj : IsAdjointable (NUpleSimplicialSpace.cells 1 Y)
      (edgeOf (NUpleSimplicialSpace.cells 1 Y) (middleLevel (oldData y)) 1 2))
    (hcap : IsSurjectiveCap hY (regionCorner y)) : IsCounitUpperLeft hY y := by
  obtain ⟨hU, hV, ⟨_, hb⟩, ⟨_, ht⟩, hA, hB, r, hr, hri⟩ := h.slabs
  rw [IsSurjectiveCap, ← lowerSlab_right, ← triangleOf_middleLevel] at hcap
  have key := isCounitSquare_of_twoSlabs hY.isSegalSpace_row hY.isSegalSpace_column
    (fun i ↦ hY.rlp_map_column _ (Function.injective_of_subsingleton (α := Fin 1) _))
    (hY.isCompleteSegalSpace_row (op ⦋1⦌)) (hY.isCompleteSegalSpace_row (op ⦋2⦌))
    hU hV hb ht hA hB hr hri hadj hcap
  have eb : (((NUpleSimplicialSpace.cells 1 Y).δ (2 : Fin 3)).app (op ⦋1⦌)).app (op ⦋0⦌)
      (upperSlab y) = pairValue y (SimplexCategory.mkOfLe (n := 3) 0 2 (by decide))
        (SimplexCategory.δ (0 : Fin 3)) (pairFace_mem (by decide) (by decide)) :=
    (map_fst_pairValue y (SimplexCategory.δ (2 : Fin 3))
      (h' := pairFace_mem (by decide) (by decide))).trans (pairValue_congr y (by decide) rfl)
  have et : triangleOf (NUpleSimplicialSpace.cells 1 Y) (middleLevel (oldData y)) 0 1 2 =
      pairValue y (SimplexCategory.mkOfLeComp (n := 3) 0 1 2 (by decide) (by decide))
        (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1) (pairFace_mem (by decide) (by decide)) :=
    triangleOf_pairValue y (i₀ := 0) (i₁ := 1) (i₂ := 2) (by decide) (by decide)
      (hm' := pairFace_mem (by decide) (by decide))
  rw [eb, et] at key
  exact key

/-- **The upper right box of a mirrored zigzag carries a counit** when its corner is a universal
cap. -/
theorem IsMirroredZigzag.isCounitUpperRight
    {y : (mapSpace (shape mirrorRegion).toDiagram Y) _⦋0⦌} (h : IsMirroredZigzag y)
    (hadj : IsAdjointable (NUpleSimplicialSpace.cells 1 Y)
      (edgeOf (NUpleSimplicialSpace.cells 1 Y) (mirroredMiddle y) 0 1))
    (hcap : IsUniversalCap hY ((mapSpace.precomp shiftedCorner Y).app (op ⦋0⦌) y)) :
    IsCounitUpperRight hY y := by
  obtain ⟨hU, hV, ⟨_, hb⟩, ⟨_, ht⟩, hA, hB, r, hr, hri⟩ := h.slabs
  rw [IsUniversalCap, ← δ_mirroredLowerSlab, ← triangleOf_mirroredMiddle] at hcap
  have key := isCounitSquare_of_mirroredSlabs hY.isSegalSpace_row hY.isSegalSpace_column
    (fun i ↦ hY.rlp_map_column _ (Function.injective_of_subsingleton (α := Fin 1) _))
    (hY.isCompleteSegalSpace_row (op ⦋1⦌)) (hY.isCompleteSegalSpace_row (op ⦋2⦌))
    hU hV hb ht hA hB hr hri hadj hcap
  have eb : (((NUpleSimplicialSpace.cells 1 Y).δ (0 : Fin 3)).app (op ⦋1⦌)).app (op ⦋0⦌)
      (mirroredUpperSlab y) = pairValue y (SimplexCategory.mkOfLe (n := 3) 1 3 (by decide))
        (SimplexCategory.δ (0 : Fin 3)) (pairFace_mem_mirror (by decide) (by decide)) :=
    (map_fst_pairValue y (SimplexCategory.δ (0 : Fin 3))
      (h' := pairFace_mem_mirror (by decide) (by decide))).trans
        (pairValue_congr y (by decide) rfl)
  have et : triangleOf (NUpleSimplicialSpace.cells 1 Y) (mirroredMiddle y) 1 2 3 =
      pairValue y (SimplexCategory.mkOfLeComp (n := 3) 1 2 3 (by decide) (by decide))
        (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1) (pairFace_mem_mirror (by decide) (by decide)) :=
    triangleOf_pairValue y (i₀ := 1) (i₁ := 2) (i₂ := 3) (by decide) (by decide)
      (hm' := pairFace_mem_mirror (by decide) (by decide))
  rw [eb, et] at key
  exact key

/-- **The counits forced by two mirrored zigzags**, in a plane with adjointable edges. -/
theorem forced_counits (hY : IsPlane Y)
    (hadj : ∀ q : levelPoint (NUpleSimplicialSpace.cells 1 Y) 1,
      IsAdjointable (NUpleSimplicialSpace.cells 1 Y) q)
    {y : (mapSpace (shape CobordismLow.Local.pairRegion).toDiagram Y) _⦋0⦌} (h : IsZigzag y)
    {y' : (mapSpace (shape mirrorRegion).toDiagram Y) _⦋0⦌} (h' : IsMirroredZigzag y')
    (e : SSet.π₀.mk ((mapSpace.precomp shiftedCorner Y).app (op ⦋0⦌) y') =
      SSet.π₀.mk (regionCorner y)) :
    IsCounitUpperLeft hY y ∧ IsCounitUpperRight hY y' :=
  ⟨h.isCounitUpperLeft (hadj _) ((h'.isSurjectiveCap hY).of_π₀_eq e),
    h'.isCounitUpperRight (hadj _) (forced hY hadj h h' e).2.2⟩

end TangleGeneral.Values

end
