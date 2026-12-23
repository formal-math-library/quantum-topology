import Canon.TangleGeneral.Higher.Proofs.Pairs.FlatMarks
import Canon.TangleGeneral.Higher.Proofs.Pairs.GraphParameter
import Canon.TangleGeneral.Higher.Proofs.Pairs.SeamTurns

/-!
# Values of the old data of births at a parameter

At one parameter the values of the old data of the configurations of births with moving marks,
read in the plane of the last two directions, are the member placed in the intervals of the pair,
with the mark of that parameter.  A mark which reads the rows reads the squares.

## Main results

* `TangleGeneral.Higher.exists_value_of_movingMark`: **the values at a parameter.**
* `TangleGeneral.Higher.ReadsRows.readsSquares`: **rows read the squares.**
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherBord HigherTangle
open HigherCat (extSimplexTop)
open CobordismLow.Local (pairIndex pairOld pairCorner pairCorner_le_old)
open CobordismGeneral.Generation (cubeOld cubeRegion)
open TangleGeneral.Continuous (constMark movingMark)
open TangleGeneral.Generation (pairIntervals)
open TangleGeneral.Values (shape shapeMap plane cubeReading cubeFaces_pairOld_le labelledFace
  faceValue prefixFace memberStep horizontalAxis)
open Canon (mapSpace)

noncomputable section

namespace TangleGeneral.Higher

variable {j m i : ℕ} {S : SSet.{0}} {p : Fin (m + 2)}
  (ι : S ⟶ (rowFrameSet (j + 1) (m + 1) p : SSet.{0}))
  (hle : cubeOld (j + 1 + m) ≤ cubeRegion (j + 1 + m))
  (g : S ⟶ ContinuousMap.yonedaPresheaf extSimplexTop (Mark (j + 1) (m + 1)))
  {u : (shape (cubeOld (j + 1 + m))).toDiagram ⋙ tensorRight S ⟶ (memberStep j m i).toDiagram}
  (hu : u ≫ (memberStep j m i).ι = Functor.whiskerRight (shapeMap hle) (tensorRight S) ≫
    movingMark (n := m + 2) (pairConfigurationTang (k := j + 1) (n := m) ι) g)
  (a : S _⦋0⦌) {v : Mark (j + 1) (m + 1)}
  (hg : ∀ s, (show C(ExtSimplex 0, Mark (j + 1) (m + 1)) from g.app _ a) s = v)

include hu hg in
/-- **The values of the reading at a parameter are the member with its mark.** -/
theorem exists_value_of_movingMark
    {w : (shape pairOld).toDiagram ⟶ plane (j + 1 + m) (memberStep j m i).toDiagram}
    (hw : mapSpace.ofHom w = (cubeReading (j + 1 + m) (cubeFaces_pairOld_le _) _).app (op ⦋0⦌)
      (mapSpace.ofHom (Local.insertAt _ a ≫ u)))
    {J : (Fin 2 → SimplexCategory)ᵒᵖ} (f : op pairIndex ⟶ J)
    (hf : labelledFace f ∈ pairCorner) :
    ∃ (hT : ((pairFamily ι true).member a).sheet.IsPlaced
        (pairIntervals (prefixFace (j + 1 + m) f).unop 0))
      (z : ((memberStep j m i).toDiagram.obj (planeFaceIndex j m J)) _⦋0⦌),
      z.1 = ((constMark (j + 1) (m + 2) v).app _).app (op ⦋0⦌)
        (((pairFamily ι true).member a).sheet.tangle hT) ∧
      faceValue (mapSpace.ofHom (shapeMap pairCorner_le_old ≫ w)) f hf =
        ((𝟙 (memberStep j m i).toDiagram : _).app _).app (op ⦋0⦌) z := by
  have hf' := pairCorner_le_old hf
  have hx := cubeFaces_pairOld_le _ (Values.prefixFace_mem_cubeFaces (j + 1 + m) (f := f) hf')
  let x₀ : (((shape (cubeOld (j + 1 + m))).toDiagram ⋙ tensorRight S).obj
      (planeFaceIndex j m J)).obj (op ⦋0⦌) := (⟨prefixFace (j + 1 + m) f, hx⟩, a)
  refine ⟨(isFlatBirth_pairFamily ι true a).isPlaced_sheet
      (contDiff_pairAxisProfile true contDiff_const)
      (isPairPlaced_pairIntervals (prefixFace (j + 1 + m) f).unop (hle hx)),
    (u.app (planeFaceIndex j m J)).app (op ⦋0⦌) x₀, ?_, ?_⟩
  · refine (ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app hu
      (planeFaceIndex j m J)) (op ⦋0⦌)) x₀).trans ?_
    exact congrArg (fun C : C(ExtSimplex 0, Mark (j + 1) (m + 1)) ↦
      TangleGeneral.Continuous.movingValue C _)
      (ContinuousMap.ext (g := ContinuousMap.const (ExtSimplex 0) v) hg)
  · show faceValue (mapSpace.ofHom w) f hf' = _
    rw [hw, cubeReading, NatTrans.comp_app_apply]
    refine (Values.faceValue_cubeShapeMaps (j + 1 + m) pairOld _ _ f hf').trans ?_
    rw [Canon.mapSpace.precomp_ofHom]
    exact congrArg (fun b ↦ (u.app (planeFaceIndex j m J)).app (op ⦋0⦌)
      (⟨prefixFace (j + 1 + m) f, hx⟩, b)) (Values.map_const_self a)

/-- A mark reading the rows reads the squares. -/
theorem ReadsRows.readsSquares {j m c : ℕ} {p : Fin (m + 2)} {v : Mark (j + 1) (m + 1)}
    (hv : ReadsRows p v) (hp : (p : ℕ) = c + 1) : ReadsSquares c v := fun a ha ↦ by
  have := p.isLt
  refine ⟨1, one_pos, fun b ↦ ?_⟩
  have e : horizontalAxis j b = Fin.castSucc (⟨j + b, by omega⟩ : Fin (j + 1 + (m + 1))) :=
    Fin.ext rfl
  let r₀ : Fin (j + 1 + (m + 1)) := ⟨j + (m - c + a), by omega⟩
  have h := hv a (Fin.le_def.2 (by omega)) r₀ (by simp [r₀]; omega) (Pi.single ⟨j + b, by omega⟩ 1)
  rw [e, ← dotProduct_single_one (v.1 a) _]
  refine Eq.trans ?_ (h.trans ?_)
  · congr 1
    funext r
    refine Fin.lastCases (n := j + 1 + (m + 1)) ?_ (fun r ↦ ?_) r
    · simp [horizontalIncl, Pi.single_apply, Fin.ext_iff]
      omega
    · simp [horizontalIncl, Pi.single_apply, Fin.ext_iff]
  · simp [r₀, Pi.single_apply, Fin.ext_iff, eq_comm]

end TangleGeneral.Higher

end
