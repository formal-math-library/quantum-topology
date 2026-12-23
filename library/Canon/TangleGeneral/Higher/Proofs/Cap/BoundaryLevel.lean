import Canon.TangleGeneral.Higher.Proofs.Cap.BandLabel
import Canon.TangleGeneral.Higher.Proofs.Members.CellMap
import Canon.TangleGeneral.Higher.Proofs.Models.Regular

/-!
# The faces of caps at their middle level

A face of a cap is empty unless the selected intervals of the last time are all the upper one.
Then the middle of their span is two, and the framing paths at the points of that level are the
framing paths along the boundary sphere, at the direction of the point in the plane.

## Main definitions

* `TangleGeneral.Higher.capFace`: a cap over selected intervals.
* `TangleGeneral.Higher.capDirection`: the directions of the points at the middle level.

## Main results

* `TangleGeneral.Higher.capTang_mem_regularSub`: the faces have no critical points.
* `TangleGeneral.Higher.spanMiddle_capFace`: a nonempty face has its middle at height two.
* `TangleGeneral.Higher.sliceLabel_capFace`: the labels of the slice there.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherBord HigherTangle
open TangleGeneral.Continuous
open TangleGeneral.Generation (cellWith IsOnBoundary)
open TangleGeneral.Slices (IsRegular spanMiddle regularSub regularPaths range_inclTime
  norm_lastVec sliceLabel sliceSimplex slicePoint sliceBord)
open scoped unitInterval

noncomputable section

namespace TangleGeneral.Higher

variable {k n : ℕ}

/-- **The boundary of the cell goes to tangles without critical points.** -/
theorem capTang_mem_regularSub {K : (Fin (k + n + 1) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}
    (z : ((cellWith (k + n) (smoothFrameSet k n : SSet.{0})).obj K).obj L)
    (h : IsOnBoundary (cellIndex (k + n + 1) (k + n + 1)) z.1.down) :
    (regularSub 0 k n).Mem ((capTang.app K).app L z) := by
  let v : Mark k n := (0, ⟨1, Matrix.PosDef.one⟩, 0)
  have hm := capMap_mem_of_isOnBoundary v z h
  rw [markedSub_filtrationCondition_zero_baseMap] at hm
  have e := congrArg (fun χ : Tang 0 k (n + 1) ⟶ Tang 0 k (n + 1) ↦ (χ.app K).app L
    ((capTang.app K).app L z)) (constMark_forgetMarks k (n + 1) v)
  exact e ▸ hm

/-- The direction moves continuously with a nonzero point of the plane. -/
theorem continuous_levelDirection {Z : Type} [TopologicalSpace Z] {τ : Z → Fin (n + 1) → ℝ}
    (hτ : Continuous τ) (h : ∀ z, τ z ≠ 0) :
    Continuous fun z ↦ levelDirection (τ z) (h z) := by
  have hw : Continuous fun z ↦ (WithLp.toLp 2 (τ z) : EuclideanSpace ℝ (Fin (n + 1))) :=
    (PiLp.continuous_toLp 2 fun _ : Fin (n + 1) ↦ ℝ).comp hτ
  refine ((((continuous_norm.comp hw).inv₀ fun z e ↦ ?_).smul hw).subtype_mk _)
  exact h z (funext fun i ↦ congrArg (fun w ↦ w i) (norm_eq_zero.1 e) :)

variable {L : SimplexCategoryᵒᵖ} (x : (smoothFrameSet k n : SSet.{0}).obj L)
  {kk : Fin (k + (n + 1)) → ℕ}
  (g : ∀ i : Fin (k + (n + 1)), Fin (kk i + 1) →o Fin (capLengths k n i + 1))

/-- A cap over selected intervals. -/
abbrev capFace : TangSimplex 0 k (n + 1) kk L.unop.len :=
  (capMember x).reindex g

/-- The paths of frames of a family. -/
abbrev framesOf : C(ExtSimplex L.unop.len, CapFrames k n) :=
  x.1

/-- The coordinates along the plane of a point in horizontal coordinates. -/
def planeCoords (s : ExtSimplex L.unop.len) (y : Fin (k + n) → ℝ) : Fin (n + 1) → ℝ :=
  leftInverse (startDir (framesOf x s)) y

/-- They are continuous. -/
theorem continuous_planeCoords :
    Continuous fun p : ExtSimplex L.unop.len × (Fin (k + n) → ℝ) ↦ planeCoords x p.1 p.2 := by
  have hD : Continuous fun p : ExtSimplex L.unop.len × (Fin (k + n) → ℝ) ↦
      startDir (framesOf x p.1) :=
    startDir.continuous.comp ((framesOf x).continuous.comp continuous_fst)
  have hi : Continuous fun p : ExtSimplex L.unop.len × (Fin (k + n) → ℝ) ↦
      leftInverse (startDir (framesOf x p.1)) :=
    continuous_iff_continuousAt.2 fun p ↦ ContinuousAt.comp (g := leftInverse)
      (f := fun p : ExtSimplex L.unop.len × (Fin (k + n) → ℝ) ↦ startDir (framesOf x p.1))
      (continuousAt_leftInverse (injective_startDir _)) hD.continuousAt
  exact hi.clm_apply continuous_snd

variable {x g} {s : ExtSimplex L.unop.len}
  {v : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + (n + 1)))}

/-- **The points of a face**: the height is four times the squared length in the plane. -/
theorem exists_of_mem_capFace (hv : v ∈ fibre (capFace x g).M s) :
    ∃ τ, (fun i : Fin (k + n) ↦ v (Sum.inr i.castSucc)) = startDir (framesOf x s) τ ∧
      v (Sum.inr (Fin.last (k + n))) = 4 * ∑ i, startDir (framesOf x s) τ i ^ 2 ∧
        ∀ i : Fin (k + n), |startDir (framesOf x s) τ i| < 1 := by
  obtain ⟨hbox, τ, hτ⟩ := (Sheet.mem_carrier_iff _).1 hv.1
  replace hτ : (fun i ↦ v (Sum.inr i)) =
      (Member.bowl (contDiff_frameDir x) (frameTurn x.1) (injective_frameTurn x.1)
        (frameTurn_zero x.1) (frameTurn_one x.1)).sheet.path (τ, s.1) := hτ
  have hd : frameDir x.1 s.1 = startDir (framesOf x s) :=
    congrArg (fun u ↦ startDir (framesOf x u)) (toSimplex_val s)
  refine ⟨τ, funext fun i ↦ ?_, ?_, fun i ↦ ?_⟩
  · rw [congrFun hτ i.castSucc, Member.sheet_path_castSucc, ← hd]
    rfl
  · rw [congrFun hτ (Fin.last (k + n)), Member.sheet_path_last, ← hd]
    rfl
  · rw [← hd]
    refine Member.abs_dir_lt_one (kk := capLengths k n) (contDiff_frameDir x) (frameTurn x.1)
      (injective_frameTurn x.1) (frameTurn_zero x.1) (frameTurn_one x.1)
      (fun i ↦ (capLengths_eq i).le) ?_ i
    rw [← hτ]
    exact hbox

/-- **A nonempty face has its middle at height two.** -/
theorem spanMiddle_capFace (hg : ∃ i, g i 0 = g i (Fin.last _))
    (hv : v ∈ fibre (capFace x g).M s) :
    spanMiddle ((capFace x g).I (lastBox (k + n))) s = 2 := by
  obtain ⟨τ, hh, ht, habs⟩ := exists_of_mem_capFace hv
  obtain ⟨i, hi⟩ := hg
  obtain ⟨ha, hb⟩ := hv.2 i
  change (standardIntervals (capLengths k n i) _).a (g i 0) s < v (Sum.inr i) at ha
  change v (Sum.inr i) < (standardIntervals (capLengths k n i) _).b (g i (Fin.last _)) s at hb
  rw [← hi] at hb
  induction i using Fin.lastCases with
  | cast j =>
    rw [congrFun hh j] at ha hb
    rcases Member.lt_a_or_b_lt (fun i ↦ (capLengths_eq i).le) _ (g j.castSucc 0) s (habs j) with
      h | h <;> linarith
  | last =>
    have hpos : 0 ≤ v (Sum.inr (Fin.last (k + n))) :=
      ht ▸ mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hone : ((g (Fin.last (k + n)) 0 : ℕ) : ℝ) = 1 := by
      have h₁ := (g (Fin.last (k + n)) 0).isLt
      have h₂ := capLengths_eq (k := k) (n := n) (Fin.last (k + n))
      rcases Nat.eq_zero_or_pos (g (Fin.last (k + n)) 0 : ℕ) with h | h
      · simp [standardIntervals, h] at hb
        linarith
      · exact_mod_cast (show (g (Fin.last (k + n)) 0 : ℕ) = 1 by omega)
    show ((standardIntervals (capLengths k n _) _).a (g (Fin.last (k + n)) 0) s +
      (standardIntervals (capLengths k n _) _).b (g (Fin.last (k + n)) (Fin.last _)) s) / 2 = 2
    have hlast : ((g (Fin.last (k + n)) (Fin.last _) : ℕ) : ℝ) = 1 :=
      (congrArg (fun j : Fin _ ↦ ((j : ℕ) : ℝ)) hi).symm.trans hone
    simp [standardIntervals, hone, hlast]
    norm_num

/-- The points at height two have nonzero coordinates along the plane. -/
theorem planeCoords_ne_zero (hv : v ∈ fibre (capFace x g).M s)
    (h2 : v (Sum.inr (Fin.last (k + n))) = 2) :
    planeCoords x s (fun i ↦ v (Sum.inr i.castSucc)) ≠ 0 ∧
      4 * ∑ i, startDir (framesOf x s)
        (planeCoords x s fun i ↦ v (Sum.inr i.castSucc)) i ^ 2 = 2 := by
  obtain ⟨τ, hh, ht, -⟩ := exists_of_mem_capFace hv
  have e : planeCoords x s (fun i ↦ v (Sum.inr i.castSucc)) = τ := by
    rw [hh]
    exact leftInverse_apply (injective_startDir _) τ
  rw [e, ← ht, h2]
  exact ⟨fun h ↦ by simp [h, h2] at ht, rfl⟩

/-- **The framing paths at height two** are those along the boundary sphere. -/
theorem regularPaths_capFace (hσ : IsRegular (capFace x g).toPBordSimplex)
    (hv : v ∈ fibre (capFace x g).M s) (h2 : v (Sum.inr (Fin.last (k + n))) = 2) :
    regularPaths (capFace x g) hσ ⟨(v, s), hv⟩ =
      bandRegularPath (framesOf x s, levelDirection _ (planeCoords_ne_zero hv h2).1) := by
  have hp : levelPoint (framesOf x s, levelDirection _ (planeCoords_ne_zero hv h2).1) =
      planeCoords x s fun i ↦ v (Sum.inr i.castSucc) :=
    levelPoint_levelDirection _ _ _ (planeCoords_ne_zero hv h2).2
  have hd : frameDir x.1 s.1 = startDir (framesOf x s) :=
    congrArg (fun u ↦ startDir (framesOf x u)) (toSimplex_val s)
  have key : ∀ t, ((capFace x g).framing s).toFun ⟨v, hv⟩ t = levelPlanes
      ((framesOf x s, levelDirection _ (planeCoords_ne_zero hv h2).1), t) := fun t ↦ by
    refine normalPlaneOf_congr (hL := Sheet.frame_injective _ _)
      (hL' := injective_levelTurn _ _ _) ?_
    show (Member.bowl (contDiff_frameDir x) (frameTurn x.1) (injective_frameTurn x.1)
      (frameTurn_zero x.1) (frameTurn_one x.1)).lineAt (_, s, t) = _
    rw [hp]
    have hc : (Member.bowl (contDiff_frameDir x) (frameTurn x.1) (injective_frameTurn x.1)
        (frameTurn_zero x.1) (frameTurn_one x.1)).sheet.coord
          (fun i ↦ v (Sum.inr i), s.1) = planeCoords x s fun i ↦ v (Sum.inr i.castSucc) := by
      show leftInverse (frameDir x.1 (toSimplex s.1).1) (horizontal k n _) = _
      rw [toSimplex_val, hd]
      rfl
    refine (congrArg (fun τ ↦ (Member.bowl (contDiff_frameDir x) (frameTurn x.1)
      (injective_frameTurn x.1) (frameTurn_zero x.1) (frameTurn_one x.1)).lineAt (τ, s, t))
        hc).trans ?_
    have hs : ∀ τ, (Member.bowl (contDiff_frameDir x) (frameTurn x.1) (injective_frameTurn x.1)
        (frameTurn_zero x.1) (frameTurn_one x.1)).slope (τ, s.1) =
          bowlSlope (startDir (framesOf x s)) τ := fun τ ↦ ContinuousLinearMap.ext fun w ↦ by
      rw [Member.slope_bowl, bowlSlope_apply, ← hd]
    show frameTurn x.1 (s, t) + ContinuousLinearMap.smulRight ((1 - (t : ℝ)) • _) _ = _
    rw [hs]
    simp only [Member.bowl, Member.ofFrame, toSimplex_val, hd]
    rfl
  exact Subtype.ext (Prod.ext (Subtype.ext (key 0)) (ContinuousMap.ext key))

variable (hσ : IsRegular (capFace x g).toPBordSimplex) (hg : ∃ i, g i 0 = g i (Fin.last _))

include hg in
/-- A point of the middle level, read in the face. -/
theorem slicePoint_last (q : Labels.points (sliceBord (capFace x g).toPBordSimplex hσ).M) :
    (slicePoint hσ q).1.1 (Sum.inr (Fin.last (k + n))) = 2 := by
  have h : (slicePoint hσ q).1.1 (Sum.inr (Fin.last (k + n))) =
      spanMiddle ((capFace x g).I (lastBox (k + n))) q.1.2 := by
    simp [slicePoint, Slices.inclTime, Slices.lastVec]
  exact h.trans (spanMiddle_capFace hg (slicePoint hσ q).2)

/-- The coordinates along the plane of the points of the middle level are continuous. -/
theorem continuous_levelCoords :
    Continuous fun q : Labels.points (sliceBord (capFace x g).toPBordSimplex hσ).M ↦
      planeCoords x q.1.2 fun i ↦ (slicePoint hσ q).1.1 (Sum.inr i.castSucc) :=
  (continuous_planeCoords x).comp₂ (continuous_snd.comp continuous_subtype_val)
    (continuous_pi fun i ↦ (PiLp.continuous_apply 2 (fun _ ↦ ℝ) (Sum.inr i.castSucc)).comp
      (continuous_fst.comp (continuous_subtype_val.comp (slicePoint hσ).continuous)))

include hg in
/-- **The directions of the points at the middle level.** -/
def capDirection : C(Labels.points (sliceBord (capFace x g).toPBordSimplex hσ).M,
    ExtSimplex L.unop.len × CapSphere n) where
  toFun q := (q.1.2, levelDirection _
    (planeCoords_ne_zero (slicePoint hσ q).2 (slicePoint_last hσ hg q)).1)
  continuous_toFun :=
    (continuous_snd.comp continuous_subtype_val).prodMk (continuous_levelDirection
      (continuous_levelCoords hσ)
      fun q ↦ (planeCoords_ne_zero (slicePoint hσ q).2 (slicePoint_last hσ hg q)).1)

include hg in
/-- **The slice at the middle level is labelled along the boundary sphere.** -/
theorem sliceLabel_capFace (q : Labels.points (sliceBord (capFace x g).toPBordSimplex hσ).M) :
    (sliceSimplex (capFace x g) hσ).label q =
      capBandLabel (framesOf x (capDirection hσ hg q).1, (capDirection hσ hg q).2) := by
  change sliceLabel _ _ (regularPaths (capFace x g) hσ (slicePoint hσ q)) = _
  exact congrArg (sliceLabel (range_inclTime 0 (k + n)) (norm_lastVec 0 (k + n)))
    (regularPaths_capFace hσ (slicePoint hσ q).2 (slicePoint_last hσ hg q))

end TangleGeneral.Higher
