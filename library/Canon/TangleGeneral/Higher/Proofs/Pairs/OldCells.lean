import Canon.TangleGeneral.Higher.Proofs.Classes.FrameGenerators
import Canon.TangleGeneral.Higher.Proofs.Pairs.FlatMarks
import Canon.TangleGeneral.Higher.Proofs.Pairs.Models
import Canon.CobordismGeneral.Generation.Proofs.Models.PairClasses

/-!
# The old data of the configurations of births among the marked tangles

On the old faces of a configuration of births at time zero the only critical point is a Morse
point of the index of the axis.  So with a constant mark which reads the rows the old data lie in
the step one above the axis, and they are the old data of the configurations in every larger class.

## Main definitions

* `TangleGeneral.Higher.birthOldCells`: **the old data as maps into the step.**

## Main results

* `TangleGeneral.Higher.birthOldCells_homOfLE`: they are those of the configurations.
* `TangleGeneral.Higher.whiskerLeft_birthOldCells`: they follow maps of parameters.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Set HigherBord HigherTangle HigherCat
open CobordismGeneral.Generation (cubePairIndex cubeRegion cubeOld deriv_deriv_pairProfile)
open CobordismLow.Sites (pairProfile)
open TangleGeneral.Generation (pairIntervals chirality)
open TangleGeneral.Continuous (constMark markedSub markedTangles)
open TangleGeneral.Labels (baseMap)
open TangleGeneral.Values (shape shapeMap)

noncomputable section

namespace TangleGeneral.Higher

variable {k n : ℕ} {p : Fin (n + 2)} {S : SSet.{0}}
  (ι : S ⟶ (rowFrameSet k (n + 1) p : SSet.{0}))
  (hle : cubeOld (k + n) ≤ cubeRegion (k + n))

/-- **The old data lie in the step one above the axis**, with a mark which reads the rows. -/
theorem pairConfigurationTang_old_mem (hp : (p : ℕ) ≤ n) {v : Mark k (n + 1)}
    (hv : ReadsRows p v) {K : (Fin (k + (n + 2)) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}
    (z : (((shape (cubeOld (k + n))).toDiagram ⋙ tensorRight S).obj K).obj L) :
    (markedPart k (n + 1) ((p : ℕ) + 1)).Mem
      (((Functor.whiskerRight (shapeMap hle) (tensorRight S) ≫ pairConfigurationTang ι ≫
        constMark k (n + 2) v).app K).app L z) :=
  Member.IsFlatBirth.tangle_constMark_mem_filtration (isFlatBirth_pairFamily ι true z.2)
    (contDiff_pairAxisProfile true contDiff_const)
    (isPairPlaced_pairIntervals z.1.1.unop (hle z.1.2)) hp hv _ fun s X hd hgr ↦ by
      have e : (fun t ↦ pairAxisProfile true (fun _ ↦ 0) (t, s.1)) = pairProfile 0 := by
        funext t
        simp [pairAxisProfile, chirality]
      rw [e] at hd ⊢
      obtain rfl : X = 1 := Generation.eq_one_of_old z.1.1.unop z.1.2 s
        (by simpa [pairAxisProfile, chirality] using hgr) hd
      exact Or.inr (Or.inl ⟨by rw [deriv_deriv_pairProfile]; norm_num, le_rfl⟩)

/-- **The old data of the configurations of births as maps into the step.** -/
def birthOldCells (hp : (p : ℕ) ≤ n) {v : Mark k (n + 1)} (hv : ReadsRows p v) :
    (shape (cubeOld (k + n))).toDiagram ⋙ tensorRight S ⟶
      (markedPart k (n + 1) ((p : ℕ) + 1)).toDiagram :=
  Local.Sub.lift (Functor.whiskerRight (shapeMap hle) (tensorRight S) ≫
    pairConfigurationTang ι ≫ constMark k (n + 2) v) _
    (pairConfigurationTang_old_mem ι hle hp hv)

/-- **They follow maps of parameters.** -/
theorem whiskerLeft_birthOldCells {S' : SSet.{0}} (θ : S' ⟶ S) (hp : (p : ℕ) ≤ n)
    {v : Mark k (n + 1)} (hv : ReadsRows p v) :
    Functor.whiskerLeft (shape (cubeOld (k + n))).toDiagram ((tensoringRight SSet.{0}).map θ) ≫
        birthOldCells ι hle hp hv =
      birthOldCells (θ ≫ ι) hle hp hv :=
  rfl

/-- **They are the old data of the configurations** in every larger class. -/
theorem birthOldCells_homOfLE (hp : (p : ℕ) ≤ n) {v : Mark k (n + 1)} (hv : ReadsRows p v)
    {W : Local.Sub (markedTangles (baseMap 0 k (n + 1 + 1)) (Mark k (n + 1)))}
    (hW : markedPart k (n + 1) ((p : ℕ) + 1) ≤ W)
    (C : (shape (cubeRegion (k + n))).toDiagram ⋙ tensorRight S ⟶ W.toDiagram)
    (hC : C ≫ W.ι = pairConfigurationTang ι ≫ constMark k (n + 2) v) :
    Functor.whiskerRight (shapeMap hle) (tensorRight S) ≫ C =
      birthOldCells ι hle hp hv ≫ Local.Sub.homOfLE hW := by
  refine NatTrans.ext (funext fun K ↦ SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun z ↦
    Subtype.ext ?_)
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app hC K) L)
    (((Functor.whiskerRight (shapeMap hle) (tensorRight S)).app K).app L z)

end TangleGeneral.Higher

end
