import Canon.TangleGeneral.Higher.Proofs.Birth.Step
import Canon.TangleGeneral.Higher.Proofs.Pairs.BirthCells
import Canon.TangleGeneral.Higher.Proofs.Pairs.Models
import Canon.TangleGeneral.Higher.Proofs.Pairs.OldCells
import Canon.TangleGeneral.Higher.Proofs.Pairs.TopMarks

/-!
# The models of births with moving marks

At the top axis no constant mark reads every plane, so the marks of the models move with their
parameters.  When at each parameter they read an aligned flat basis of the plane, as the top marks
do, the models give, on every axis, the configurations and the moving long box of the step of
births: the old data lie in the earlier step, the upper left box is new, and the long box starts
at the configuration and ends in the earlier step, outside the middle in between.

## Main definitions

* `TangleGeneral.Higher.ReadsModels ι g`: the marks reading the models.
* `TangleGeneral.Higher.movingOldCells`: **the old data as maps into the earlier step.**
* `TangleGeneral.Higher.movingCells`: **the configurations in the middle.**
* `TangleGeneral.Higher.movingConfiguration`, `movingBend`: the configurations and the moving
  long box, with the marks.

## Main results

* `TangleGeneral.Higher.readsModels_topMarks`: **the top marks read the models at the top axis.**
* `TangleGeneral.Higher.movingCells_old`, `cellPathEnd_movingBend`: the maps fit together.
* `TangleGeneral.Higher.not_mem_movingCells_upperLeft`, `not_mem_movingBend_start`,
  `movingBend_mem_finish`, `not_mem_movingBend_middle`: their ends.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Set HigherBord HigherTangle
open HigherCat (extSimplexTop)
open CobordismGeneral.Generation (cubeIndex cubeOld cubeRegion cubeOld_le cubeCell_le cubeLong_le
  deriv_deriv_pairProfile)
open CobordismLow.Sites (pairProfile)
open TangleGeneral.Generation (pathEnds chirality)
open TangleGeneral.Labels (baseMap)
open TangleGeneral.Local (Sub)
open TangleGeneral.Values (shape shapeMap)
open TangleGeneral.Continuous

noncomputable section

namespace TangleGeneral.Higher

variable {k n : ℕ} {p : Fin (n + 2)} {S : SSet.{0}}
  (ι : S ⟶ (rowFrameSet k (n + 1) p : SSet.{0}))
  (g : S ⟶ ContinuousMap.yonedaPresheaf extSimplexTop (Mark k (n + 1)))

/-- The marks read, at each parameter, an aligned flat basis of the plane of the models. -/
def ReadsModels : Prop :=
  ∀ {L : SimplexCategoryᵒᵖ} (z : S.obj L) (s : ExtSimplex L.unop.len),
    ReadsBasis p ((show C(ExtSimplex L.unop.len, Mark k (n + 1)) from g.app L z) s)
      (((pairFamily ι true).member z).dir s.1)

/-- **The top marks read the models at the top axis.** -/
theorem readsModels_topMarks (G : InnerProduct (k + (n + 2))) (b : Bool)
    (ι : S ⟶ (rowFrameSet k (n + 1) (Fin.last (n + 1)) : SSet.{0})) :
    ReadsModels ι (topMarks G b ι) := fun z s ↦
  (isFlatBirth_pairFamily ι true z).readsBasis_of_topCovectors (b := b) (s := s)
    (topMarks_app_fst G b ι true (fun _ _ ↦ 0) (fun _ ↦ contDiff_const) (fun _ _ _ ↦ rfl) z s)

/-- **The configurations of the models**, with the marks of their parameters. -/
abbrev movingConfiguration :
    (shape (cubeRegion (k + n))).toDiagram ⋙ tensorRight S ⟶
      markedTangles (k := k) (n := n + 2) (baseMap 0 k (n + 2)) (Mark k (n + 1)) :=
  movingMark (k := k) (n := n + 2) (pairConfigurationTang ι) g

section Old

variable (hle : cubeOld (k + n) ≤ cubeRegion (k + n)) (hg : ReadsModels ι g)

include hg in
/-- The old data lie in the step one above the axis. -/
theorem movingConfiguration_old_mem {K : (Fin (k + (n + 2)) → SimplexCategory)ᵒᵖ}
    {L : SimplexCategoryᵒᵖ}
    (z : (((shape (cubeOld (k + n))).toDiagram ⋙ tensorRight S).obj K).obj L) :
    (markedPart k (n + 1) ((p : ℕ) + 1)).Mem
      (((Functor.whiskerRight (shapeMap hle) (tensorRight S) ≫
        movingConfiguration ι g).app K).app L z) :=
  (isFlatBirth_pairFamily ι true z.2).tangle_movingMark_mem_filtration
    (contDiff_pairAxisProfile true contDiff_const)
    (isPairPlaced_pairIntervals z.1.1.unop (hle z.1.2)) _ _ (hg z.2) fun s X hd hgr ↦ by
      have e : (fun t ↦ pairAxisProfile true (fun _ ↦ 0) (t, s.1)) = pairProfile 0 := by
        funext t
        simp [pairAxisProfile, chirality]
      rw [e] at hd ⊢
      obtain rfl : X = 1 := Generation.eq_one_of_old z.1.1.unop z.1.2 s
        (by simpa [pairAxisProfile, chirality] using hgr) hd
      exact Or.inr (Or.inl ⟨by rw [deriv_deriv_pairProfile]; norm_num, le_rfl⟩)

/-- **The old data of the configurations with moving marks as maps into the step.** -/
def movingOldCells :
    (shape (cubeOld (k + n))).toDiagram ⋙ tensorRight S ⟶
      (markedPart k (n + 1) ((p : ℕ) + 1)).toDiagram :=
  Sub.lift (Functor.whiskerRight (shapeMap hle) (tensorRight S) ≫
    movingConfiguration ι g) _
    (movingConfiguration_old_mem ι g hle hg)

/-- **They are the old data of the configurations** in every larger class. -/
theorem movingOldCells_homOfLE
    {W : Sub (markedTangles (baseMap 0 k (n + 1 + 1)) (Mark k (n + 1)))}
    (hW : markedPart k (n + 1) ((p : ℕ) + 1) ≤ W)
    (C : (shape (cubeRegion (k + n))).toDiagram ⋙ tensorRight S ⟶ W.toDiagram)
    (hC : C ≫ W.ι = movingConfiguration ι g) :
    Functor.whiskerRight (shapeMap hle) (tensorRight S) ≫ C =
      movingOldCells ι g hle hg ≫ Sub.homOfLE hW := by
  refine NatTrans.ext (funext fun K ↦ SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun z ↦
    Subtype.ext ?_)
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app hC K) L)
    (((Functor.whiskerRight (shapeMap hle) (tensorRight S)).app K).app L z)

end Old

/-- **The moving long box of the models**, with the marks of its parameters. -/
abbrev movingBend :
    HigherCat.representable.{0} (cubeIndex (k + n + 2)) ⋙ tensorRight (S ⊗ Δ[1]) ⟶
      markedTangles (k := k) (n := n + 2) (baseMap 0 k (n + 2)) (Mark k (n + 1)) :=
  movingMark (k := k) (n := n + 2) (movingBoxTang ι true) (CartesianMonoidalCategory.fst S Δ[1] ≫ g)

/-- **The moving long box starts outside the earlier step.** -/
theorem not_mem_movingBend_start (L : SimplexCategoryᵒᵖ) (u : S.obj L) :
    ¬ (markedPart k (n + 1) ((p : ℕ) + 1)).Mem
      (((movingBend ι g).app (op (cubeIndex (k + n + 2)))).app L
        (ULift.up (𝟙 _), (SSet.ι₀ : S ⟶ S ⊗ Δ[1]).app L u)) :=
  not_mem_bend_start _ (fun y ↦ isFlatBirth_movingFamily ι true y) _ (fun _ ↦ rfl) _ _ _
    fun _ h ↦ h

/-- **It ends in the earlier step.** -/
theorem movingBend_mem_finish (L : SimplexCategoryᵒᵖ) (u : S.obj L) :
    (markedPart k (n + 1) ((p : ℕ) + 1)).Mem
      (((movingBend ι g).app (op (cubeIndex (k + n + 2)))).app L
        (ULift.up (𝟙 _), (SSet.ι₁ : S ⟶ S ⊗ Δ[1]).app L u)) :=
  bend_mem_of_finish _ (fun y ↦ isFlatBirth_movingFamily ι true y) _ (fun _ ↦ rfl) _ _ _

/-- **Over neither end it is in the middle.** -/
theorem not_mem_movingBend_middle (L : SimplexCategoryᵒᵖ) (y : (S ⊗ Δ[1] : SSet.{0}).obj L)
    (hy : y ∉ (pathEnds S).obj L) :
    ¬ (markedSub (middleCondition k (n + 1) ((p : ℕ) + 1)) (baseMap 0 k (n + 2))).Mem
      (((movingBend ι g).app (op (cubeIndex (k + n + 2)))).app L (ULift.up (𝟙 _), y)) :=
  not_mem_bend_middle _ (fun y ↦ isFlatBirth_movingFamily ι true y) y hy _ _ _ fun _ h ↦ h

section Middle

variable (hg : ReadsModels ι g)
  {P : ∀ {K : (Fin (k + (n + 2)) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ},
    ((markedTangles (baseMap 0 k (n + 2)) (Mark k (n + 1))).obj K).obj L → Prop}
  (hP : (newMarking (baseMap 0 k (n + 2))
    (filtrationCondition k (n + 1) ((p : ℕ) + 1))).IsCentreCondition P)
  (hPg : ∀ {K : (Fin (k + (n + 2)) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}
    (z : (((shape (cubeRegion (k + n))).toDiagram ⋙ tensorRight S).obj K).obj L),
    P (((movingConfiguration ι g).app K).app L z))

include hg hPg

/-- **The configurations with moving marks in the middle.** -/
def movingCells :
    (shape (cubeRegion (k + n))).toDiagram ⋙ tensorRight S ⟶ (birthMiddle p hP).toDiagram :=
  Sub.lift (movingConfiguration ι g) _ fun z ↦
    (isFlatBirth_pairFamily ι true z.2).mem_oneNewSub (contDiff_pairAxisProfile true contDiff_const)
      _ _ (isPairPlaced_pairIntervals z.1.1.unop z.1.2) (hg z.2)
      (fun _ _ hd ↦ deriv_deriv_pairAxisProfile_ne_zero hd) (X₀ := -1) (h₀ := 1)
      (fun s ↦ pairAxisProfile_concave s.1) (fun _ _ hb ↦ hb) hP (hPg z)

/-- They are the configurations of the models, with the marks. -/
theorem movingCells_ι :
    movingCells ι g hg hP hPg ≫ (birthMiddle p hP).ι =
      movingConfiguration ι g :=
  rfl

/-- **Their old data are those of the step.** -/
theorem movingCells_old :
    Functor.whiskerRight (shapeMap (cubeOld_le (k + n)) ≫ shapeMap (cubeCell_le (k + n)))
        (tensorRight S) ≫ movingCells ι g hg hP hPg =
      movingOldCells ι g ((cubeOld_le (k + n)).trans (cubeCell_le (k + n))) hg ≫
        Sub.homOfLE (markedPart_le_birthMiddle hP) :=
  (congrArg (fun φ ↦ Functor.whiskerRight φ (tensorRight S) ≫ movingCells ι g hg hP hPg)
      (Sub.homOfLE_comp _ _)).trans
    (movingOldCells_homOfLE ι g _ hg _ _ (movingCells_ι ι g hg hP hPg))

/-- **Their long box is the start of the moving one.** -/
theorem cellPathEnd_movingBend :
    cellPathEnd (cubeIndex (k + n + 2)) SSet.ι₀ ≫ movingBend ι g =
      Functor.whiskerRight (longCell (k + n) ≫ shapeMap (cubeLong_le (k + n))) (tensorRight S) ≫
        movingCells ι g hg hP hPg ≫ (birthMiddle p hP).ι := by
  rw [movingCells_ι]
  ext K L ⟨x, u⟩
  exact congrArg (movingValue (g.app L u))
    (congrArg (((Labels.ofTang 0 k (n + 2)).app K).app L)
      ((birthFamily_sameOn (CartesianMonoidalCategory.fst S Δ[1] ≫ ι) true
        (fun {L} (y : (S ⊗ Δ[1] : SSet.{0}).obj L) ↦ bendTime y)
        (fun _ ↦ Generation.contDiff_edgeTime _ _)
        (fun φ _ s ↦ Generation.edgeTime_comp φ.unop _ s) (SSet.ι₀ : S ⟶ S ⊗ Δ[1])
        (fun _ _ ↦ 0) (fun _ ↦ contDiff_const) (fun _ _ _ ↦ rfl) u fun s ↦ by
          simpa using bendTime_of_const (y := (SSet.ι₀ : S ⟶ S ⊗ Δ[1]).app L u) (e := 0)
            (fun _ ↦ rfl) s).tangle_eq (funext fun _ ↦ rfl) _ _))

/-- **Their upper left box is new.** -/
theorem not_mem_movingCells_upperLeft (L : SimplexCategoryᵒᵖ) (u : S.obj L) :
    ¬ (markedPart k (n + 1) ((p : ℕ) + 1)).Mem
      (((Functor.whiskerRight (upperLeftCell (k + n) ≫ shapeMap (cubeCell_le (k + n)))
          (tensorRight S) ≫ movingCells ι g hg hP hPg ≫ (birthMiddle p hP).ι).app
            (op (cubeIndex (k + n + 2)))).app L (ULift.up (𝟙 _), u)) := by
  intro hmem
  rw [movingCells_ι] at hmem
  let s : ExtSimplex L.unop.len := ⟨Pi.single 0 1, by simp⟩
  obtain ⟨hd, hd', he, -⟩ := pairAxisProfile_concave s.1
  have hbox := axisPoint_mem_upperLeft (k + n) s
  have hI := isPlacedOver_pairFamily ι
    (((upperLeftCell (k + n) ≫ shapeMap (cubeCell_le (k + n))).app
      (op (cubeIndex (k + n + 2)))).app L (ULift.up (𝟙 _))) u
  rw [markedPart, ← unmarked_newMarking (G₀ := filtrationCondition k (n + 1) ((p : ℕ) + 1))
    (isGoodOffHorizontal_classCondition _ _)] at hmem
  refine hmem (axisPoint (k + n) (-1) (pairAxisProfile true (fun _ ↦ 0) (-1, s.1))) s
    ⟨((isFlatBirth_pairFamily ι true u).isPoint_horizontal_iff
      (contDiff_pairAxisProfile true contDiff_const) hI
      ((show C(ExtSimplex L.unop.len, Mark k (n + 1)) from g.app L u) s)).2 ⟨-1, hd, rfl, ?_⟩,
    (isFlatBirth_pairFamily ι true u).isBadAt_of_concave
      (contDiff_pairAxisProfile true contDiff_const) hI (g.app L u) (fun _ hJ ↦ hJ) hd hd' ?_⟩ <;>
    rwa [he]

end Middle

end TangleGeneral.Higher
