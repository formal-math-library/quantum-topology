import Canon.TangleGeneral.Higher.Proofs.Pairs.CornerMarks
import Canon.TangleGeneral.Higher.Proofs.Pairs.MirroredCells
import Canon.TangleGeneral.Higher.Proofs.Pairs.PairBirth

/-!
# The corner of the births in a step

The configurations of a pair and the mirrored ones over the parameters have, with one mark which
reads the rows, the bending caps between their corners in the step two above the axis.

## Main results

* `TangleGeneral.Higher.π₀_mk_corner_pairBirthCells`: **the corners lie in one component.**
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat
open CobordismLow.Local (pairRegion)
open CobordismGeneral.Generation (cubeRegion cubeFaces)
open CobordismGeneral.Values (mirrorRegion)
open TangleGeneral.Values (shape plane cubeReading shiftedCorner regionCorner)
open Canon (mapSpace)

noncomputable section

namespace TangleGeneral.Higher

variable {k n : ℕ} {p : Fin (n + 2)} {S : SSet.{0}}
  (ι : S ⟶ (rowFrameSet k (n + 1) p : SSet.{0})) (hp : (p : ℕ) ≤ n) {v : Mark k (n + 1)}
  (hv : ReadsRows p v)

/-- **At every parameter the shifted corner of the mirrored configuration is joined in the step to
the corner of the configuration of a pair.** -/
theorem π₀_mk_corner_pairBirthCells (a : S _⦋0⦌)
    {w : (shape pairRegion).toDiagram ⟶
      plane (k + n) (markedPart k (n + 1) ((p : ℕ) + 2)).toDiagram}
    (hw : mapSpace.ofHom w =
      (cubeReading (k + n) (s := pairRegion) (S := cubeRegion (k + n)) le_rfl _).app _
        ((Local.member _ _ S).app (op ⦋0⦌) (a, mapSpace.ofHom (pairBirthCells ι hp hv))))
    {w' : (shape mirrorRegion).toDiagram ⟶
      plane (k + n) (markedPart k (n + 1) ((p : ℕ) + 2)).toDiagram}
    (hw' : mapSpace.ofHom w' =
      (cubeReading (k + n) (S := cubeFaces (k + n) mirrorRegion) le_rfl _).app _
        ((Local.member _ _ S).app (op ⦋0⦌) (a, mapSpace.ofHom (mirroredBirthCells ι hp hv)))) :
    SSet.π₀.mk (mapSpace.ofHom (shiftedCorner ≫ w')) =
      SSet.π₀.mk (regionCorner (mapSpace.ofHom w)) :=
  π₀_mk_corner_of_isFlatBirth (pairFamily ι true) (pairFamily ι false) pairIntervals_spatial
    (isPlacedOver_pairFamily ι) mirrorIntervals_spatial (isPlacedOver_mirrorFamily ι) v
    (𝟙 (markedPart k (n + 1) ((p : ℕ) + 2)).toDiagram) (pairBirthCells ι hp hv)
    (pairBirthCells_ι ι hp hv) (mirroredBirthCells ι hp hv) (mirroredBirthCells_ι ι hp hv) a
    (isFlatBirth_pairFamily ι true a) (isFlatBirth_pairFamily ι false a) (fun _ ↦ rfl)
    (fun _ ↦ rfl) rfl
    (fun g h ↦ cornerCap_mem_markedPart _ hp hv (Nat.le_succ _) a _ g h)
    (by simpa only [Category.comp_id] using hw) (by simpa only [Category.comp_id] using hw')

end TangleGeneral.Higher
