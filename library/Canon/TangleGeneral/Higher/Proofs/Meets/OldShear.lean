import Canon.TangleGeneral.Higher.Proofs.Meets.MeetMark
import Canon.TangleGeneral.Higher.Proofs.Meets.OldBirths
import Canon.TangleGeneral.Higher.Proofs.Pairs.TopCells

/-!
# Old data with the sheared marks of a meet

The steps up to that above the axis do not see the shear in the covector of the axis.  So marks
reading the models, sheared by natural maps to squeeze and carried to the end of their paths, keep
the old data in the step above the axis.  Shearing by the stages between the identity and the maps
joins them there to the old data of the models.  A constant mark reading the rows reads the models
below the top axis, and gives the old data of births; at the top axis the marks are those of either
sign.

## Main definitions

* `TangleGeneral.Higher.shearedMarks A μ`: moving marks sheared by natural maps to squeeze.
* `TangleGeneral.Higher.shearMarks A v`: the same for one mark.

## Main results

* `TangleGeneral.Higher.shearedMarks_mem`: they keep the old data in the step.
* `TangleGeneral.Higher.π₀_mk_movedOldCells_shearedMarks`: **the moved old data with sheared marks
  are joined to the old data of the models.**
* `TangleGeneral.Higher.π₀_mk_movedOldCells_shearMarks`: **with one mark, to those of births.**
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Set Matrix
open HigherBord HigherTangle
open HigherCat (extSimplexTop)
open CobordismGeneral.Generation (cubePairIndex cubeRegion cubeOld)
open TangleGeneral.Generation (edgeTime_comp contDiff_edgeTime)
open TangleGeneral.Continuous
open TangleGeneral.Labels (baseMap pathStart LabelledSimplex ofTang)
open TangleGeneral.Values (shape shapeMap)
open Canon (mapSpace)
open scoped ContDiff

noncomputable section

namespace TangleGeneral.Higher

variable {k n : ℕ} {p : Fin (n + 2)}

/-- Values good wherever others are give tangles in a class wherever those do. -/
theorem movingMark_mem_of_good {m : ℕ} {Y : Local.Diagram (k + (m + 1))} {S : SSet.{0}}
    {V : Type} [TopologicalSpace V] {G : MarkCondition k (m + 1) V}
    (Φ : Y ⋙ tensorRight S ⟶ Tang 0 k (m + 1))
    {w w' : S ⟶ ContinuousMap.yonedaPresheaf extSimplexTop V}
    (h : ∀ {L : SimplexCategoryᵒᵖ} (z : S.obj L) (s : ExtSimplex L.unop.len) U e,
      G.Good U e ((show C(ExtSimplex L.unop.len, V) from w.app L z) s) →
        G.Good U e ((show C(ExtSimplex L.unop.len, V) from w'.app L z) s))
    {K : (Fin (k + (m + 1)) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}
    (z : ((Y ⋙ tensorRight S).obj K).obj L)
    (hM : (markedSub G (baseMap 0 k (m + 1))).Mem (((movingMark Φ w).app K).app L z)) :
    (markedSub G (baseMap 0 k (m + 1))).Mem (((movingMark Φ w').app K).app L z) := by
  intro s e a ha
  let σ : LabelledSimplex (r := 0) (pathStart (markProj (baseMap 0 k (m + 1)) V))
      (fun i ↦ (K.unop i).len) L.unop.len := ((movingMark Φ w).app K).app L z
  let σ' : LabelledSimplex (r := 0) (pathStart (markProj (baseMap 0 k (m + 1)) V))
      (fun i ↦ (K.unop i).len) L.unop.len := ((movingMark Φ w').app K).app L z
  have he : e ∈ (simplexMembers σ' s).base.union := (isTangFamily_simplexMembers σ').mem_union ha
  have hgood := hM s e _ (label_simplexMembers_of_mem σ he)
  rw [label_simplexMembers_of_mem σ' he] at ha
  obtain rfl := Option.some_injective _ ha
  exact h z.2 s _ e hgood

/-- Unchanged coordinates have no shear. -/
theorem axisShift_id :
    axisShift (ContinuousLinearMap.id ℝ (Fin (k + (n + 1)) → ℝ)) = 1 := by
  refine ContinuousLinearMap.ext fun y ↦ ?_
  simp [axisShift, axisEntry]

/-- A mark is that sheared by the identity. -/
theorem shearRowMark_id (v : Mark k (n + 1)) :
    shearRowMark p (ContinuousLinearMap.id ℝ (Fin (k + (n + 1)) → ℝ)) v = v := by
  rw [shearRowMark, axisShift_id, horizontalLift_one]
  simp [ContinuousLinearMap.one_def, LinearMap.toMatrix'_id]

section

/-- The sheared mark is continuous in the map and the mark. -/
theorem continuousAt_shearRowMark_pair {A : (Fin (k + (n + 1)) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ)}
    {δ : ℝ} (h : IsRowPositive p A δ) (v : Mark k (n + 1)) :
    ContinuousAt (fun q : ((Fin (k + (n + 1)) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ)) ×
      Mark k (n + 1) ↦ shearRowMark p q.1 q.2) (A, v) := by
  have hc : ContDiff ℝ ∞ (axisEntry (k := k) (n := n)) :=
    (contDiff_apply ℝ ℝ _).comp (contDiff_id.clm_apply contDiff_const)
  have hU : ContDiffAt ℝ ∞ (axisShift (k := k) (n := n)) A :=
    contDiffAt_const.add (ContDiffAt.smulRight (contDiffAt_const.sub
      ((hc.contDiffAt.inv h.axisEntry_pos.ne').smul (contDiffAt_const.clm_comp contDiffAt_id)))
        contDiffAt_const)
  have hM : Continuous fun U : (Fin (k + (n + 1)) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ) ↦
      LinearMap.toMatrix' (horizontalLift U).toLinearMap := by
    refine continuous_matrix fun i j ↦ ?_
    simp only [LinearMap.toMatrix'_apply, ContinuousLinearMap.coe_coe]
    unfold horizontalLift
    fun_prop
  have hv : Continuous fun r : (Fin (k + (n + 1 + 1)) → ℝ) ×
      Matrix (Fin (k + (n + 1 + 1))) (Fin (k + (n + 1 + 1))) ℝ ↦ r.1 ᵥ* r.2 :=
    continuous_fst.matrix_vecMul continuous_snd
  refine ContinuousAt.prodMk (ContinuousAt.update continuousAt_snd.fst p ?_) continuousAt_snd.snd
  let X := ((Fin (k + (n + 1)) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ)) × Mark k (n + 1)
  have h₁ : ContinuousAt (fun q : X ↦ q.2.1 p) (A, v) :=
    ((continuous_apply p).comp continuous_snd.fst).continuousAt
  have hS : ContinuousAt (fun q : X ↦ axisShift q.1) (A, v) :=
    ContinuousAt.comp (g := axisShift (k := k) (n := n)) (f := fun q : X ↦ q.1) (x := (A, v))
      hU.continuousAt continuousAt_fst
  have h₂ : ContinuousAt
      (fun q : X ↦ LinearMap.toMatrix' (horizontalLift (axisShift q.1)).toLinearMap) (A, v) :=
    ContinuousAt.comp (g := fun U : (Fin (k + (n + 1)) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ) ↦
      LinearMap.toMatrix' (horizontalLift U).toLinearMap) (f := fun q : X ↦ axisShift q.1)
      (x := (A, v)) hM.continuousAt hS
  exact ContinuousAt.comp (g := fun r : (Fin (k + (n + 1 + 1)) → ℝ) ×
      Matrix (Fin (k + (n + 1 + 1))) (Fin (k + (n + 1 + 1))) ℝ ↦ r.1 ᵥ* r.2)
    (f := fun q : X ↦ (q.2.1 p, LinearMap.toMatrix' (horizontalLift (axisShift q.1)).toLinearMap))
    (x := (A, v)) hv.continuousAt (h₁.prodMk h₂)

variable {S : SSet.{0}}
  (A : ∀ {L : SimplexCategoryᵒᵖ}, S.obj L → (Fin (L.unop.len + 1) → ℝ) →
    (Fin (k + (n + 1)) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ))
  (hA : ∀ {L : SimplexCategoryᵒᵖ} (z : S.obj L), ContDiff ℝ ∞ (A z))
  (hpos : ∀ {L : SimplexCategoryᵒᵖ} (z : S.obj L) y, ∃ δ, IsRowPositive p (A z y) δ)
  (hAmap : ∀ {L L' : SimplexCategoryᵒᵖ} (φ : L ⟶ L') (z : S.obj L)
    (s : ExtSimplex L'.unop.len), A (S.map φ z) s.1 = A z (ExtSimplex.map φ.unop.toOrderHom s).1)
  (μ : S ⟶ ContinuousMap.yonedaPresheaf extSimplexTop (Mark k (n + 1)))

/-- **The moving marks sheared by natural maps to squeeze.** -/
def shearedMarks : S ⟶ ContinuousMap.yonedaPresheaf extSimplexTop (Mark k (n + 1)) where
  app L := ↾fun z ↦ (⟨fun s ↦ shearRowMark p (A z s.1)
      ((show C(ExtSimplex L.unop.len, Mark k (n + 1)) from μ.app L z) s),
    continuous_iff_continuousAt.2 fun s ↦
      (continuousAt_shearRowMark_pair (hpos z s.1).choose_spec _).comp
        (f := fun s : ExtSimplex L.unop.len ↦
          (A z s.1, (show C(ExtSimplex L.unop.len, Mark k (n + 1)) from μ.app L z) s))
        (((hA z).continuous.comp continuous_subtype_val).continuousAt.prodMk
          (map_continuous (show C(ExtSimplex L.unop.len, Mark k (n + 1)) from
            μ.app L z)).continuousAt)⟩ :
    C(ExtSimplex L.unop.len, Mark k (n + 1)))
  naturality L L' φ := by
    ext z
    refine ContinuousMap.ext fun s ↦ congrArg₂ (shearRowMark p) (hAmap φ z s) ?_
    exact congrArg (fun a : C(ExtSimplex L'.unop.len, Mark k (n + 1)) ↦ a s)
      (NatTrans.naturality_apply μ φ z)

variable (ι : S ⟶ (rowFrameSet k (n + 1) p : SSet.{0}))
  (hle : cubeOld (k + n) ≤ cubeRegion (k + n)) (hμ : ReadsModels ι μ)

include hμ in
/-- **They keep the old data in the step one above the axis.** -/
theorem shearedMarks_mem {K : (Fin (k + (n + 2)) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}
    (z : (((shape (cubeOld (k + n))).toDiagram ⋙ tensorRight S).obj K).obj L) :
    (markedPart k (n + 1) ((p : ℕ) + 1)).Mem
      (((movingMark (oldPairTang ι hle) (shearedMarks A hA hpos hAmap μ)).app K).app L z) :=
  movingMark_mem_of_good (m := n + 1) (oldPairTang ι hle) (w := μ)
    (fun _ _ _ _ h ↦ (good_filtrationCondition_shearRowMark_iff le_rfl).2 h) z
    (movingConfiguration_old_mem ι μ hle hμ z)

/-- **The moved old data with sheared marks are joined to the old data of the models.** -/
theorem π₀_mk_movedOldCells_shearedMarks
    (η : S ⟶ ContinuousMap.yonedaPresheaf extSimplexTop (Fin (k + (n + 2)) → ℝ)) :
    SSet.π₀.mk (mapSpace.ofHom (movedOldCells ι hle A hA hpos hAmap η
        (shearedMarks A hA hpos hAmap μ)
        fun z ↦ shearedMarks_mem A hA hpos hAmap μ ι hle hμ z)) =
      SSet.π₀.mk (mapSpace.ofHom (movingOldCells ι μ hle hμ)) := by
  let W := shearedMarks (S := (S ⊗ Δ[1] : SSet.{0})) (p := p)
    (fun {L} z y ↦ segmentStage (A z.1 y) (cylinderTime z y))
    (fun z ↦ by
      have hσ : ContDiff ℝ ∞ fun y ↦ Real.smoothTransition (2 * cylinderTime z y - 1) :=
        Real.smoothTransition.contDiff.comp
          ((contDiff_const.mul (contDiff_edgeTime _ _)).sub contDiff_const)
      exact ((contDiff_const.sub hσ).smul contDiff_const).add (hσ.smul (hA z.1)))
    (fun z y ↦ ⟨_, (hpos z.1 y).choose_spec.segmentStage _⟩)
    (fun φ z s ↦ congrArg₂ segmentStage (hAmap φ z.1 s) (edgeTime_comp φ.unop _ s))
    (fst S Δ[1] ≫ μ)
  have h₀ : SSet.ι₀ ≫ W = μ := by
    ext L z
    refine ContinuousMap.ext fun s ↦ ?_
    let y : (S ⊗ Δ[1] : SSet.{0}).obj L := (SSet.ι₀ : S ⟶ S ⊗ Δ[1]).app L z
    have hy : cylinderTime y s.1 = 0 := by
      simpa using cylinderTime_of_const (z := y) (b := 0)
        (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext (SSet.ι₀_app_snd_apply z)))) s
    show shearRowMark p (segmentStage (A z s.1) (cylinderTime y s.1)) _ = _
    rw [hy]
    simp [segmentStage, Real.smoothTransition.zero_of_nonpos, shearRowMark_id]
    rfl
  have h₁ : SSet.ι₁ ≫ W = shearedMarks A hA hpos hAmap μ := by
    ext L z
    refine ContinuousMap.ext fun s ↦ ?_
    let y : (S ⊗ Δ[1] : SSet.{0}).obj L := (SSet.ι₁ : S ⟶ S ⊗ Δ[1]).app L z
    have hy : cylinderTime y s.1 = 1 := by
      simpa using cylinderTime_of_const (z := y) (b := 1)
        (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext (SSet.ι₁_app_snd_apply z)))) s
    show shearRowMark p (segmentStage (A z s.1) (cylinderTime y s.1)) _ = _
    rw [hy]
    norm_num [segmentStage]
    rfl
  have e := π₀_mk_movedOldCells ι hle A hA hpos hAmap η W
    (fun z ↦ shearedMarks_mem _ _ _ _ _ (fst S Δ[1] ≫ ι) hle (fun z s ↦ hμ z.1 s) z)
    (fun z ↦ h₁ ▸ shearedMarks_mem A hA hpos hAmap μ ι hle hμ z)
    (u₀ := movingOldCells ι μ hle hμ) (h₀.symm ▸ rfl)
  simpa only [h₁] using e

end

variable {S : SSet.{0}}
  (A : ∀ {L : SimplexCategoryᵒᵖ}, S.obj L → (Fin (L.unop.len + 1) → ℝ) →
    (Fin (k + (n + 1)) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ))
  (hA : ∀ {L : SimplexCategoryᵒᵖ} (z : S.obj L), ContDiff ℝ ∞ (A z))
  (hpos : ∀ {L : SimplexCategoryᵒᵖ} (z : S.obj L) y, ∃ δ, IsRowPositive p (A z y) δ)
  (hAmap : ∀ {L L' : SimplexCategoryᵒᵖ} (φ : L ⟶ L') (z : S.obj L)
    (s : ExtSimplex L'.unop.len), A (S.map φ z) s.1 = A z (ExtSimplex.map φ.unop.toOrderHom s).1)

/-- The marks with one value. -/
abbrev constMarks (v : Mark k (n + 1)) :
    S ⟶ ContinuousMap.yonedaPresheaf extSimplexTop (Mark k (n + 1)) where
  app L := ↾fun _ ↦ ContinuousMap.const _ v

/-- **One mark sheared by natural maps to squeeze.** -/
abbrev shearMarks (v : Mark k (n + 1)) :
    S ⟶ ContinuousMap.yonedaPresheaf extSimplexTop (Mark k (n + 1)) :=
  shearedMarks A hA hpos hAmap (constMarks v)

variable (ι : S ⟶ (rowFrameSet k (n + 1) p : SSet.{0}))
  (hle : cubeOld (k + n) ≤ cubeRegion (k + n)) (hp : (p : ℕ) ≤ n) {v : Mark k (n + 1)}
  (hv : ReadsRows p v)

include hp hv in
/-- One mark reading the rows reads the models. -/
theorem readsModels_constMarks : ReadsModels ι (constMarks v) := fun z s ↦
  (isFlatBirth_pairFamily ι true z).readsBasis_of_readsRows hp hv s

include hle hp hv in
/-- **They keep the old data in the step one above the axis.** -/
theorem shearMarks_mem {K : (Fin (k + (n + 2)) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}
    (z : (((shape (cubeOld (k + n))).toDiagram ⋙ tensorRight S).obj K).obj L) :
    (markedPart k (n + 1) ((p : ℕ) + 1)).Mem
      (((movingMark (oldPairTang ι hle) (shearMarks A hA hpos hAmap v)).app K).app L z) :=
  shearedMarks_mem A hA hpos hAmap (constMarks v) ι hle (readsModels_constMarks ι hp hv) z

/-- **The moved old data with one sheared mark are joined to the old data of births.** -/
theorem π₀_mk_movedOldCells_shearMarks
    (η : S ⟶ ContinuousMap.yonedaPresheaf extSimplexTop (Fin (k + (n + 2)) → ℝ)) :
    SSet.π₀.mk (mapSpace.ofHom (movedOldCells ι hle A hA hpos hAmap η
        (shearMarks A hA hpos hAmap v)
        fun z ↦ shearMarks_mem A hA hpos hAmap ι hle hp hv z)) =
      SSet.π₀.mk (mapSpace.ofHom (birthOldCells ι hle hp hv)) := by
  refine (π₀_mk_movedOldCells_shearedMarks A hA hpos hAmap (constMarks v) ι hle
    (readsModels_constMarks ι hp hv) η).trans ?_
  have e₁ : movingOldCells ι (constMarks v) hle (readsModels_constMarks ι hp hv) ≫
      (markedPart k (n + 1) ((p : ℕ) + 1)).ι =
        movingMark (k := k) (n := n + 1 + 1) (oldPairTang ι hle) (constMarks v) := rfl
  have e₂ := birthOldCells_ι_eq_movingMark ι hle hp hv (w := constMarks v) fun _ ↦ rfl
  exact congrArg (fun u ↦ SSet.π₀.mk (mapSpace.ofHom u))
    ((cancel_mono (markedPart k (n + 1) ((p : ℕ) + 1)).ι).1 (e₁.trans e₂.symm))

end TangleGeneral.Higher
