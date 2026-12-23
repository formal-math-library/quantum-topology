import Canon.TangleGeneral.Values.Proofs.Bridge.Cells
import Canon.TangleGeneral.Values.Proofs.CubeShape

/-!
# The values of maps out of cubes over shapes, read in the plane

A map out of the faces of a cube over a shape, read as a map of the shape into the plane, has at a
face its value at the face with the whole cube in front.

## Main definitions

* `TangleGeneral.Values.prefixFace`: the face with the whole cube in front.

## Main results

* `TangleGeneral.Values.faceValue_cubeShapeMaps`: **the values in the plane.**
-/

open CategoryTheory Simplicial Opposite
open CobordismGeneral.Values (consIndex)
open CobordismGeneral.Generation (prefixIndex cubeFaces lastFace)
open Canon (mapSpace)

noncomputable section

namespace TangleGeneral.Values

variable {p : Fin 2 → SimplexCategory}

/-- The face over a face of the last two directions with the whole cube in front. -/
def prefixFace (j : ℕ) {J : (Fin 2 → SimplexCategory)ᵒᵖ} (f : op p ⟶ J) :
    op (prefixIndex j p) ⟶ (planeIndex j).op.obj J :=
  match j with
  | 0 => f
  | j + 1 => consHom (𝟙 ⦋1⦌) (prefixFace j f)

/-- Its part in the last two directions is the face. -/
theorem lastFace_prefixFace (j : ℕ) {J : (Fin 2 → SimplexCategory)ᵒᵖ} (f : op p ⟶ J) :
    lastFace j (labelledFace (prefixFace j f)) = labelledFace f := by
  induction j with
  | zero => rfl
  | succ j ih => exact ih

/-- The values of a map out of a spread shape read one direction lower. -/
theorem faceValue_spreadMaps {N : ℕ} {K : Fin N → SimplexCategory} (s : Faces K)
    (C : Local.Diagram (N + 1)) (y : (mapSpace (shape (consFaces s)).toDiagram C) _⦋0⦌)
    {J : (Fin N → SimplexCategory)ᵒᵖ} (f : op K ⟶ J) (h) (h') :
    faceValue ((spreadMaps ⦋1⦌ (shape s).toDiagram C).hom.app (op ⦋0⦌)
        ((mapSpace.precomp (consShapeIso s).hom C).app (op ⦋0⦌) y)) f h =
      faceValue y (consHom (d := (consIndex ⦋1⦌ N).op.obj J) (𝟙 ⦋1⦌) f) h' :=
  rfl

/-- **The values of a map out of the cube over a shape, read in the plane.** -/
theorem faceValue_cubeShapeMaps (j : ℕ) (s : Faces p) (C : Local.Diagram (j + 2))
    (y : (mapSpace (shape (cubeFaces j s)).toDiagram C) _⦋0⦌)
    {J : (Fin 2 → SimplexCategory)ᵒᵖ} (f : op p ⟶ J) (h : labelledFace f ∈ s) :
    faceValue ((cubeShapeMaps j s C).hom.app (op ⦋0⦌) y) f h =
      faceValue y (prefixFace j f)
        (show lastFace j (labelledFace (prefixFace j f)) ∈ s from
          (lastFace_prefixFace j f).symm ▸ h) := by
  induction j with
  | zero => exact faceValue_congr y rfl
  | succ j ih =>
    have e : (cubeShapeMaps (j + 1) s C).hom =
        mapSpace.precomp (consShapeIso (cubeFaces j s)).hom C ≫
          (spreadMaps ⦋1⦌ (shape (cubeFaces j s)).toDiagram C).hom ≫
            (cubeShapeMaps j s ((consIndex ⦋1⦌ (j + 2)).op ⋙ C)).hom := by
      change (mapSpace.precomp ((spread ⦋1⦌ (j + 2)).map (cubeShapeIso j s).hom ≫
          (consShapeIso (cubeFaces j s)).hom) C ≫ (spreadMaps ⦋1⦌ _ C).hom ≫
          (cubeMaps j _ _).hom : _) = _
      rw [Canon.mapSpace.precomp_comp, Category.assoc, ← Category.assoc (mapSpace.precomp
        ((spread ⦋1⦌ (j + 2)).map (cubeShapeIso j s).hom) C), ← spreadMaps_precomp, Category.assoc]
      rfl
    have hm : labelledFace (prefixFace j f) ∈ cubeFaces j s :=
      show lastFace j (labelledFace (prefixFace j f)) ∈ s from
        (lastFace_prefixFace j f).symm ▸ h
    let y₁ := (spreadMaps ⦋1⦌ (shape (cubeFaces j s)).toDiagram C).hom.app (op ⦋0⦌)
      ((mapSpace.precomp (consShapeIso (cubeFaces j s)).hom C).app (op ⦋0⦌) y)
    have e₀ : (cubeShapeMaps (j + 1) s C).hom.app (op ⦋0⦌) y =
        (cubeShapeMaps j s ((consIndex ⦋1⦌ (j + 2)).op ⋙ C)).hom.app (op ⦋0⦌) y₁ := by
      rw [e]
      rfl
    rw [e₀]
    refine (ih ((consIndex ⦋1⦌ (j + 2)).op ⋙ C) y₁).trans ?_
    exact faceValue_spreadMaps (cubeFaces j s) C y (prefixFace j f) hm _

end TangleGeneral.Values

end
