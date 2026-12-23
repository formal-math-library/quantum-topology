import Canon.TangleGeneral.Values.Proofs.Mirror.Corner
import Canon.TangleGeneral.Values.Proofs.Mirror.Values

/-!
# Universal caps read backwards

Reading the first direction backwards and exchanging the outer vertices of the corner carries maps
out of the corner into a plane to those into the plane read backwards, with the same square and
the same triangle on its top.  It keeps universal caps and exchanges the sides with the left
short edge with those with the right one.

## Main definitions

* `TangleGeneral.Values.cornerReading`, `rightReading`: maps out of the corner, and out of its
  sides with the right short edge, read backwards.

## Main results

* `TangleGeneral.Values.capClasses_eq_preimage_cornerReading`: **universal caps are kept.**
* `TangleGeneral.Values.partReading_comp_precomp`: reading backwards commutes with restriction.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open CobordismLow.DimensionTwo.DualPart
open CobordismLow.Local (pairCorner cornerLeft pairIndex)
open Canon (mapSpace)

noncomputable section

namespace TangleGeneral.Values

variable (Y : Local.Diagram 2)

/-- Maps out of part of the corner read backwards, as maps out of the flipped part. -/
def partReading {s t : Faces pairIndex} (h : flipFaces t = s) :
    mapSpace (shape t).toDiagram Y ⟶ mapSpace (shape s).toDiagram (reverse 0 Y) :=
  cornerMirror Y t ≫ mapSpace.precomp (shapeMap h.ge) (reverse 0 Y)

/-- Reading backwards as maps out of the flipped part itself. -/
theorem partReading_rfl (t : Faces pairIndex) :
    partReading Y (rfl : flipFaces t = flipFaces t) = cornerMirror Y t := by
  rw [partReading, show shapeMap (le_refl (flipFaces t)) = 𝟙 _ from rfl,
    Canon.mapSpace.precomp_id, Category.comp_id]

/-- Reading a part of the corner backwards is an isomorphism. -/
theorem isIso_partReading {s t : Faces pairIndex} (h : flipFaces t = s) (ht : t ≤ pairCorner) :
    IsIso (partReading Y h) := by
  subst h
  rw [partReading_rfl]
  exact isIso_cornerMirror Y ht

/-- Maps out of the corner, read backwards. -/
abbrev cornerReading :
    mapSpace (shape pairCorner).toDiagram Y ⟶ mapSpace (shape pairCorner).toDiagram (reverse 0 Y) :=
  partReading Y flipFaces_pairCorner

/-- Maps out of the sides with the right short edge, read backwards. -/
abbrev rightReading :
    mapSpace (shape cornerRight).toDiagram Y ⟶
      mapSpace (shape cornerLeft).toDiagram (reverse 0 Y) :=
  partReading Y flipFaces_cornerRight

/-- Reading backwards commutes with restriction. -/
theorem partReading_comp_precomp {s t s' t' : Faces pairIndex} (h : flipFaces t = s)
    (h' : flipFaces t' = s') (ht : t ≤ t') (hs : s ≤ s') :
    partReading Y h' ≫ mapSpace.precomp (shapeMap hs) (reverse 0 Y) =
      mapSpace.precomp (shapeMap ht) Y ≫ partReading Y h := by
  rw [partReading, partReading, ← Category.assoc (mapSpace.precomp _ Y), precomp_cornerMirror,
    Category.assoc, Category.assoc, ← Canon.mapSpace.precomp_comp,
    ← Canon.mapSpace.precomp_comp]
  rfl

variable {Y}

/-- The values of a map read backwards. -/
theorem faceValue_partReading {s t : Faces pairIndex} (h : flipFaces t = s)
    (y : (mapSpace (shape t).toDiagram Y) _⦋0⦌) {J : (Fin 2 → SimplexCategory)ᵒᵖ}
    (f : op pairIndex ⟶ J) (hf : labelledFace f ∈ s) (hf' : labelledFace (flipMap f) ∈ t) :
    faceValue ((partReading Y h).app (op ⦋0⦌) y) f hf = faceValue y (flipMap f) hf' := by
  subst h
  rw [partReading_rfl]
  exact faceValue_cornerMirror Y y f hf

/-- The square of a map out of the corner read backwards is its square. -/
theorem capBox_cornerReading (y : (mapSpace (shape pairCorner).toDiagram Y) _⦋0⦌) :
    capBox ((cornerReading Y).app (op ⦋0⦌) y) = capBox y := by
  have e : flipMap (pairMap (SimplexCategory.mkOfLe (n := 3) 1 3 (by decide))
      (SimplexCategory.δ (2 : Fin 3))) =
      pairMap (SimplexCategory.mkOfLe (n := 3) 1 3 (by decide)) (SimplexCategory.δ (2 : Fin 3)) :=
    Quiver.Hom.unop_inj (funext fun i ↦ by fin_cases i <;> decide)
  refine (faceValue_partReading flipFaces_pairCorner y _ _ ?_).trans (faceValue_congr y e)
  rw [e]
  exact pairFace_mem_corner (by decide) (by decide) (Or.inl (by decide))

/-- The triangle on the top of a map out of the corner read backwards is its triangle. -/
theorem capTop_cornerReading (y : (mapSpace (shape pairCorner).toDiagram Y) _⦋0⦌) :
    capTop ((cornerReading Y).app (op ⦋0⦌) y) = capTop y := by
  have e : flipMap (pairMap (SimplexCategory.mkOfLeComp (n := 3) 1 2 3 (by decide) (by decide))
      (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1)) =
      pairMap (SimplexCategory.mkOfLeComp (n := 3) 1 2 3 (by decide) (by decide))
        (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1) :=
    Quiver.Hom.unop_inj (funext fun i ↦ by fin_cases i <;> decide)
  refine (faceValue_partReading flipFaces_pairCorner y _ _ ?_).trans (faceValue_congr y e)
  rw [e]
  exact pairFace_mem_corner (by decide) (by decide) (Or.inr (by decide))

/-- **A universal cap read backwards is a universal cap, and conversely.** -/
theorem isUniversalCap_cornerReading_iff (hY : IsPlane Y)
    (y : (mapSpace (shape pairCorner).toDiagram Y) _⦋0⦌) :
    IsUniversalCap hY.reverse ((cornerReading Y).app (op ⦋0⦌) y) ↔ IsUniversalCap hY y := by
  have hrows := isSegalSpace_reverseFirst_row hY.isSegalSpace_row
  have hcols := isSegalSpace_reverseFirst_column hY.isSegalSpace_column
  refine ⟨fun h ↦ ?_,
    isUniversalCap_reverse hY (capBox_cornerReading y) (capTop_cornerReading y)⟩
  rw [IsUniversalCap, capBox_cornerReading, capTop_cornerReading] at h
  exact IsUnitSquare.map
    (isUnitSquare_reverseFirst hrows hcols
      (IsUnitSquare.map h (cellsReverseIso Y).hom hrows hcols))
    (unreverse _) hY.isSegalSpace_row hY.isSegalSpace_column

/-- **Universal caps are those read backwards to universal caps.** -/
theorem capClasses_eq_preimage_cornerReading (hY : IsPlane Y) :
    capClasses hY = SSet.mapπ₀ (cornerReading Y) ⁻¹' capClasses hY.reverse := by
  refine Set.ext fun c ↦ ?_
  obtain ⟨y, rfl⟩ := SSet.π₀.mk_surjective c
  rw [Set.mem_preimage, SSet.mapπ₀_mk, mk_mem_capClasses_iff, mk_mem_capClasses_iff]
  exact (isUniversalCap_cornerReading_iff hY y).symm

end TangleGeneral.Values
