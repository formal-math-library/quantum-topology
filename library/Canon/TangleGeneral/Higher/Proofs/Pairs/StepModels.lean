import Canon.TangleGeneral.Higher.Proofs.Birth.Step
import Canon.TangleGeneral.Higher.Proofs.Pairs.BirthCells
import Canon.TangleGeneral.Higher.Proofs.Pairs.Models

/-!
# The models of the step of births

Below the top axis the models of births over parameters of planes onto the rows, with a mark
reading the rows, give the configurations and the moving long box of the step of births: the long
box moves from the configuration and starts outside the earlier step.

## Main definitions

* `TangleGeneral.Higher.modelCells`: **the configurations in the middle.**
* `TangleGeneral.Higher.modelBend`: the moving long box.

## Main results

* `TangleGeneral.Higher.cellPathEnd_modelBend`: **the long box starts at the configurations.**
* `TangleGeneral.Higher.not_mem_modelBend_start`: it starts outside the earlier step.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherBord HigherTangle
open CobordismGeneral.Generation (cubeIndex cubeRegion cubeLong_le)
open TangleGeneral.Labels (baseMap)
open TangleGeneral.Local (Sub)
open TangleGeneral.Values (shape shapeMap)
open TangleGeneral.Continuous

noncomputable section

namespace TangleGeneral.Higher

variable {k m : ℕ} {p : Fin (m + 2)} {S : SSet.{0}}
  (ι : S ⟶ (rowFrameSet k (m + 1) p : SSet.{0})) (v : Mark k (m + 1))

/-- **The moving long box of the models**, with a mark. -/
abbrev modelBend :
    HigherCat.representable.{0} (cubeIndex (k + m + 2)) ⋙ tensorRight (S ⊗ Δ[1]) ⟶
      markedTangles (k := k) (n := m + 2) (baseMap 0 k (m + 2)) (Mark k (m + 1)) :=
  bendMap (movingFamily ι true) (fun y ↦ isFlatBirth_movingFamily ι true y) v

/-- **The moving long box starts outside the earlier step.** -/
theorem not_mem_modelBend_start (L : SimplexCategoryᵒᵖ) (u : S.obj L) :
    ¬ (markedPart k (m + 1) ((p : ℕ) + 1)).Mem
      (((modelBend ι v).app (op (cubeIndex (k + m + 2)))).app L
        (ULift.up (𝟙 _), (SSet.ι₀ : S ⟶ S ⊗ Δ[1]).app L u)) :=
  not_mem_bendMap_start _ (fun y ↦ isFlatBirth_movingFamily ι true y) v _ (fun _ ↦ rfl) _ _
    fun _ h ↦ h

variable (hp : (p : ℕ) ≤ m) (hv : ReadsRows p v)
  {P : ∀ {K : (Fin (k + (m + 2)) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ},
    ((markedTangles (baseMap 0 k (m + 2)) (Mark k (m + 1))).obj K).obj L → Prop}
  (hP : (newMarking (baseMap 0 k (m + 2))
    (filtrationCondition k (m + 1) ((p : ℕ) + 1))).IsCentreCondition P)
  (hPv : ∀ {K : (Fin (k + (m + 2)) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}
    (z : (((shape (cubeRegion (k + m))).toDiagram ⋙ tensorRight S).obj K).obj L),
    P (((pairConfigurationTang ι ≫ constMark k (m + 2) v).app K).app L z))

include hp hv hPv

/-- **The configurations of the models in the middle.** -/
def modelCells :
    (shape (cubeRegion (k + m))).toDiagram ⋙ tensorRight S ⟶ (birthMiddle p hP).toDiagram :=
  birthCells (pairFamily ι true) (fun z ↦ isFlatBirth_pairFamily ι true z) v hp hv hP hPv

/-- They are the configurations of the models, with the mark. -/
theorem modelCells_ι :
    modelCells ι v hp hv hP hPv ≫ (birthMiddle p hP).ι =
      pairConfigurationTang ι ≫ constMark k (m + 2) v := by
  unfold modelCells birthCells birthMap pairConfigurationTang
  rfl

/-- **Their long box is the start of the moving one.** -/
theorem cellPathEnd_modelBend :
    cellPathEnd (cubeIndex (k + m + 2)) SSet.ι₀ ≫ modelBend ι v =
      Functor.whiskerRight (longCell (k + m) ≫ shapeMap (cubeLong_le (k + m))) (tensorRight S) ≫
        modelCells ι v hp hv hP hPv ≫ (birthMiddle p hP).ι :=
  cellPathEnd_bendMap (pairFamily ι true) (fun z ↦ isFlatBirth_pairFamily ι true z) v
    (movingFamily ι true) (fun y ↦ isFlatBirth_movingFamily ι true y) fun {L} u ↦
    birthFamily_sameOn (CartesianMonoidalCategory.fst S Δ[1] ≫ ι) true
      (fun {L} (y : (S ⊗ Δ[1] : SSet.{0}).obj L) ↦ bendTime y)
      (fun _ ↦ Generation.contDiff_edgeTime _ _)
      (fun φ _ s ↦ Generation.edgeTime_comp φ.unop _ s) (SSet.ι₀ : S ⟶ S ⊗ Δ[1])
      (fun _ _ ↦ 0) (fun _ ↦ contDiff_const) (fun _ _ _ ↦ rfl) u fun s ↦ by
        simpa using bendTime_of_const (y := (SSet.ι₀ : S ⟶ S ⊗ Δ[1]).app L u) (e := 0)
          (fun _ ↦ rfl) s

end TangleGeneral.Higher
