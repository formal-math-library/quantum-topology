import Canon.TangleGeneral.Higher.Proofs.Meets.OldPath
import Canon.TangleGeneral.Higher.Proofs.Meets.SqueezedPoints
import Canon.TangleGeneral.Higher.Proofs.Meets.SqueezePath
import Canon.TangleGeneral.Higher.Proofs.Pairs.OldCells

/-!
# The old data of moved configurations of births

Along the squeezing paths of natural positive maps flat births stay squeezed, so their
configurations stay placed and have on the old faces the horizontal points of the flat ones.  So
where marks moving along an edge keep the old data in the step one above the axis, the old data
moved to the end of the paths, with the marks at the end carried and any weights, lie in that step
and are joined there to the old data with the marks at the start.

## Main definitions

* `TangleGeneral.Higher.movedOldCells`: **the moved old data as maps into the step.**

## Main results

* `TangleGeneral.Higher.movedOldCells_ι`: what they are.
* `TangleGeneral.Higher.π₀_mk_movedOldCells`: **they are joined to the old data at
  the start.**
* `TangleGeneral.Higher.birthOldCells_ι_eq_movingMark`: with a constant mark these are
  `birthOldCells`.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Set
open HigherBord HigherTangle
open HigherCat (extSimplexTop)
open CobordismGeneral.Generation (cubePairIndex cubeRegion cubeOld)
open TangleGeneral.Generation (pairIntervals contDiff_edgeTime)
open TangleGeneral.Continuous (markedSub markedTangles movingMark movingValue)
open TangleGeneral.Labels (baseMap)
open TangleGeneral.Values (shape shapeMap corepToRepresentable)
open Canon (mapSpace)
open scoped ContDiff

noncomputable section

namespace TangleGeneral.Higher

variable {k n : ℕ} {p : Fin (n + 2)} {S : SSet.{0}}
  (ι : S ⟶ (rowFrameSet k (n + 1) p : SSet.{0}))
  (hle : cubeOld (k + n) ≤ cubeRegion (k + n))
  (A : ∀ {L : SimplexCategoryᵒᵖ}, S.obj L → (Fin (L.unop.len + 1) → ℝ) →
    (Fin (k + (n + 1)) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ))
  (hA : ∀ {L : SimplexCategoryᵒᵖ} (z : S.obj L), ContDiff ℝ ∞ (A z))
  (hpos : ∀ {L : SimplexCategoryᵒᵖ} (z : S.obj L) y, ∃ δ, IsRowPositive p (A z y) δ)
  (hAmap : ∀ {L L' : SimplexCategoryᵒᵖ} (φ : L ⟶ L') (z : S.obj L)
    (s : ExtSimplex L'.unop.len), A (S.map φ z) s.1 = A z (ExtSimplex.map φ.unop.toOrderHom s).1)

/-- The squeezing paths of the maps of the parameters. -/
abbrev squeezeMoves {L : SimplexCategoryᵒᵖ} (z : S.obj L)
    (q : (Fin (L.unop.len + 1) → ℝ) × ℝ) :
    (Fin (k + (n + 1)) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ) :=
  squeezePath p (A z q.1) q.2

/-- **The configurations of births moved to the end of the squeezing paths.** -/
abbrev movedPairFamily : MemberFamily k (n + 1) S :=
  (pairFamily ι true).linearEnd (squeezeMoves (p := p) A)
    (fun z ↦ contDiff_squeezePath (hA z) (hpos z))
    (fun z w ↦ isUnit_squeezePath (hpos z w.1).choose_spec w.2)
    (fun φ z s t ↦ congrArg (fun B ↦ squeezePath p B t) (hAmap φ z s))
    fun _ _ ↦ squeezePath_zero _

/-- Marks carried to the end, with weights. -/
abbrev squeezedMarks
    (η : S ⟶ ContinuousMap.yonedaPresheaf extSimplexTop (Fin (k + (n + 2)) → ℝ))
    (w : S ⟶ ContinuousMap.yonedaPresheaf extSimplexTop (Mark k (n + 1))) :
    S ⟶ ContinuousMap.yonedaPresheaf extSimplexTop (Mark k (n + 1)) :=
  pushedMarks (squeezeMoves (p := p) A) (fun z ↦ contDiff_squeezePath (hA z) (hpos z))
    (fun z w ↦ isUnit_squeezePath (hpos z w.1).choose_spec w.2)
    (fun φ z s t ↦ congrArg (fun B ↦ squeezePath p B t) (hAmap φ z s))
    (fun _ _ ↦ 1) (fun _ ↦ contDiff_const) (fun _ _ _ ↦ rfl) η w

/-- Moved configurations are squeezed at every stage. -/
theorem isSqueezedBirth_movedPair {L : SimplexCategoryᵒᵖ} (z : S.obj L)
    {u : (Fin (L.unop.len + 1) → ℝ) → ℝ} (hI : ∀ y, u y ∈ Icc (0 : ℝ) 1) (hc : ContDiff ℝ ∞ u) :
    (((pairFamily ι true).member z).linearImage (squeezeMoves (p := p) A z) hI
      (contDiff_squeezePath (hA z) (hpos z))
      (fun w ↦ isUnit_squeezePath (hpos z w.1).choose_spec w.2) (fun _ ↦ squeezePath_zero _)
      hc).IsSqueezedBirth p (pairAxisProfile true fun _ ↦ 0)
        fun s ↦ ((pairFamily ι true).member z).dir s.1 :=
  (isFlatBirth_pairFamily ι true z).isSqueezedBirth_linearImage (A := A z) (fun _ ↦ rfl) (hpos z)
    hI _ _ _ hc

/-- The configurations are placed on the old faces. -/
theorem isPlacedOver_pairFamily_old (hle : cubeOld (k + n) ≤ cubeRegion (k + n)) :
    (pairFamily ι true).IsPlacedOver (pairIntervals (𝟙 (cubePairIndex (k + n))))
      ((shape (cubeOld (k + n))).ι ≫ corepToRepresentable _) :=
  fun x z ↦ (isFlatBirth_pairFamily ι true z).isPlaced_sheet
    (contDiff_pairAxisProfile true contDiff_const)
    (isPairPlaced_pairIntervals x.1.unop (hle x.2))

/-- The configurations on the old faces, as tangles with parameters. -/
abbrev oldPairTang : (shape (cubeOld (k + n))).toDiagram ⋙ tensorRight S ⟶ Tang 0 k (n + 1 + 1) :=
  (pairFamily ι true).toTang pairIntervals_spatial (isPlacedOver_pairFamily_old ι hle)

/-- The moved configurations are placed on the old faces. -/
theorem isPlacedOver_movedPairFamily (hle : cubeOld (k + n) ≤ cubeRegion (k + n)) :
    (movedPairFamily ι A hA hpos hAmap).IsPlacedOver (pairIntervals (𝟙 (cubePairIndex (k + n))))
      ((shape (cubeOld (k + n))).ι ≫ corepToRepresentable _) :=
  fun x z ↦ (isSqueezedBirth_movedPair ι A hA hpos z (fun _ ↦ ⟨zero_le_one, le_rfl⟩)
    contDiff_const).isPlaced_sheet (contDiff_pairAxisProfile true contDiff_const)
      (isPairPlaced_pairIntervals x.1.unop (hle x.2))

variable (η : S ⟶ ContinuousMap.yonedaPresheaf extSimplexTop (Fin (k + (n + 2)) → ℝ))
  (w : S ⟶ ContinuousMap.yonedaPresheaf extSimplexTop (Mark k (n + 1)))
  (hw : ∀ {K : (Fin (k + (n + 2)) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}
    (z : (((shape (cubeOld (k + n))).toDiagram ⋙ tensorRight S).obj K).obj L),
    (markedPart k (n + 1) ((p : ℕ) + 1)).Mem
      (((movingMark (oldPairTang ι hle) w).app K).app L z))

include hw in
/-- **The moved old data lie in the step one above the axis.** -/
theorem movedPairFamily_mem {K : (Fin (k + (n + 2)) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}
    (z : (((shape (cubeOld (k + n))).toDiagram ⋙ tensorRight S).obj K).obj L) :
    (markedPart k (n + 1) ((p : ℕ) + 1)).Mem
      (((movingMark ((movedPairFamily ι A hA hpos hAmap).toTang pairIntervals_spatial
          (isPlacedOver_movedPairFamily ι A hA hpos hAmap hle))
        (squeezedMarks A hA hpos hAmap η w)).app K).app L z) :=
  MemberFamily.mem_classCondition_linearImage (pairFamily ι true)
    (A := squeezeMoves (p := p) A) (hA := fun z ↦ contDiff_squeezePath (hA z) (hpos z))
    (hu := fun z w ↦ isUnit_squeezePath (hpos z w.1).choose_spec w.2)
    (h₀ := fun _ _ ↦ squeezePath_zero _)
    (hAmap := fun φ z s t ↦ congrArg (fun B ↦ squeezePath p B t) (hAmap φ z s))
    pairIntervals_spatial (isPlacedOver_pairFamily_old ι hle) η w hw (fun _ _ ↦ 1)
    (fun _ _ ↦ ⟨zero_le_one, le_rfl⟩) (fun _ ↦ contDiff_const) (fun _ _ _ ↦ rfl)
    (isPlacedOver_movedPairFamily ι A hA hpos hAmap hle)
    (fun x z _ _ h0 hb ↦
      (Member.IsSqueezedBirth.mem_boxFamily_iff (isFlatBirth_pairFamily ι true z)
        (isSqueezedBirth_movedPair ι A hA hpos z (fun _ ↦ ⟨zero_le_one, le_rfl⟩) contDiff_const)
        (contDiff_pairAxisProfile true contDiff_const)
        (isPairPlaced_pairIntervals x.1.unop (hle x.2)) h0).1 hb) z

/-- **The moved old data as maps into the step.** -/
def movedOldCells :
    (shape (cubeOld (k + n))).toDiagram ⋙ tensorRight S ⟶
      (markedPart k (n + 1) ((p : ℕ) + 1)).toDiagram :=
  Local.Sub.lift (movingMark ((movedPairFamily ι A hA hpos hAmap).toTang pairIntervals_spatial
      (isPlacedOver_movedPairFamily ι A hA hpos hAmap hle))
    (squeezedMarks A hA hpos hAmap η w)) _
    fun z ↦ movedPairFamily_mem ι hle A hA hpos hAmap η w hw z

/-- They are the moved configurations with the marks carried. -/
theorem movedOldCells_ι :
    movedOldCells ι hle A hA hpos hAmap η w hw ≫ (markedPart k (n + 1) ((p : ℕ) + 1)).ι =
      movingMark ((movedPairFamily ι A hA hpos hAmap).toTang pairIntervals_spatial
        (isPlacedOver_movedPairFamily ι A hA hpos hAmap hle))
        (squeezedMarks A hA hpos hAmap η w) :=
  rfl

omit w hw

/-- **They are joined to the old data at the start**, along marks moving inside the step. -/
theorem π₀_mk_movedOldCells
    (W : (S ⊗ Δ[1] : SSet.{0}) ⟶ ContinuousMap.yonedaPresheaf extSimplexTop (Mark k (n + 1)))
    (hW : ∀ {K : (Fin (k + (n + 2)) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}
      (z : (((shape (cubeOld (k + n))).toDiagram ⋙ tensorRight (S ⊗ Δ[1] : SSet.{0})).obj K).obj L),
      (markedPart k (n + 1) ((p : ℕ) + 1)).Mem
        (((movingMark (((pairFamily ι true).restrict (fst S Δ[1])).toTang pairIntervals_spatial
          fun x z ↦ isPlacedOver_pairFamily_old ι hle x z.1) W).app K).app L z))
    (hw₁ : ∀ {K : (Fin (k + (n + 2)) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}
      (z : (((shape (cubeOld (k + n))).toDiagram ⋙ tensorRight S).obj K).obj L),
      (markedPart k (n + 1) ((p : ℕ) + 1)).Mem
        (((movingMark (oldPairTang ι hle) (SSet.ι₁ ≫ W)).app K).app L z))
    {u₀ : (shape (cubeOld (k + n))).toDiagram ⋙ tensorRight S ⟶
      (markedPart k (n + 1) ((p : ℕ) + 1)).toDiagram}
    (hu₀ : u₀ ≫ (markedPart k (n + 1) ((p : ℕ) + 1)).ι =
      movingMark (k := k) (n := n + 1 + 1) (oldPairTang ι hle) (SSet.ι₀ ≫ W)) :
    SSet.π₀.mk (mapSpace.ofHom (movedOldCells ι hle A hA hpos hAmap η (SSet.ι₁ ≫ W) hw₁)) =
      SSet.π₀.mk (mapSpace.ofHom u₀) :=
  MemberFamily.π₀_mk_eq_of_linearPath (pairFamily ι true)
    (A := squeezeMoves (p := p) A) (hA := fun z ↦ contDiff_squeezePath (hA z) (hpos z))
    (hu := fun z w ↦ isUnit_squeezePath (hpos z w.1).choose_spec w.2)
    (h₀ := fun _ _ ↦ squeezePath_zero _)
    (hAmap := fun φ z s t ↦ congrArg (fun B ↦ squeezePath p B t) (hAmap φ z s))
    pairIntervals_spatial (isPlacedOver_pairFamily_old ι hle)
    (fun x z ↦ (isSqueezedBirth_movedPair ι A hA hpos z.1 (cylinderTime_mem z)
      (contDiff_edgeTime _ _)).isPlaced_sheet (contDiff_pairAxisProfile true contDiff_const)
        (isPairPlaced_pairIntervals x.1.unop (hle x.2)))
    η W hW
    (fun x z _ _ h0 hb ↦
      (Member.IsSqueezedBirth.mem_boxFamily_iff (isFlatBirth_pairFamily ι true z.1)
        (isSqueezedBirth_movedPair ι A hA hpos z.1 (cylinderTime_mem z) (contDiff_edgeTime _ _))
        (contDiff_pairAxisProfile true contDiff_const)
        (isPairPlaced_pairIntervals x.1.unop (hle x.2)) h0).1 hb)
    (isPlacedOver_movedPairFamily ι A hA hpos hAmap hle) hu₀
    (movedOldCells_ι ι hle A hA hpos hAmap η (SSet.ι₁ ≫ W) hw₁)

/-- **With a constant mark** the old data at the start are those of the configurations of births. -/
theorem birthOldCells_ι_eq_movingMark (hp : (p : ℕ) ≤ n) {v : Mark k (n + 1)}
    (hv : ReadsRows p v) {w : S ⟶ ContinuousMap.yonedaPresheaf extSimplexTop (Mark k (n + 1))}
    (h : ∀ {L : SimplexCategoryᵒᵖ} (z : S.obj L), w.app L z = ContinuousMap.const _ v) :
    birthOldCells ι hle hp hv ≫ (markedPart k (n + 1) ((p : ℕ) + 1)).ι =
      movingMark (k := k) (n := n + 1 + 1) (oldPairTang ι hle) w := by
  ext K L ⟨x, z⟩
  change _ = movingValue (w.app L z) _
  rw [h z]
  rfl

end TangleGeneral.Higher
