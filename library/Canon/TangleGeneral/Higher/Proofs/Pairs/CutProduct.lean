import Canon.TangleGeneral.Higher.Proofs.Cap.Turns.Smooth
import Canon.TangleGeneral.Higher.Proofs.Pairs.CutBoundary

/-!
# The straight products of the cut caps on the boundary of their corner

A face with a point of the boundary of the corner has its middle at height two, and its slice
there lies in that of the top face of the cap over the sheared plane.  So it is labelled on the
band as that slice is, by the directions of its points.

## Main definitions

* `TangleGeneral.Higher.cutProduct`: the middle level of a face, labelled on the band.

## Main results

* `TangleGeneral.Higher.cutProduct_receive`: it is received as the waiting slice.
* `TangleGeneral.Higher.cutProduct_spatial`, `cutProduct_reindex`: it commutes with the structure
  maps.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Set Function HigherBord HigherTangle
open HigherCat
open CobordismGeneral.Generation (cubeFaces)
open CobordismLow.Local (cornerBoundary)
open TangleGeneral.Continuous
open TangleGeneral.Slices (IsRegular spanMiddle sliceSimplex sliceBord slicePoint sliceLabel
  regularPaths inclTime labelPlane delayLabel absorbPath absorbPath_withPath
  slicedPlane_absorbPath)
open TangleGeneral.Labels (LabelledSimplex pathStart pathMap)
open TangleGeneral.Values (shape)
open scoped unitInterval

noncomputable section

namespace TangleGeneral.Higher

variable {k n : ℕ}

/-- In the cell: the upper interval of the last time, all in the other directions. -/
def topSelection (k n : ℕ) (i : Fin (k + (n + 1))) :
    Fin (capLengths k n i + 1) →o Fin (capLengths k n i + 1) :=
  if i = Fin.last (k + n) then OrderHom.const _ (Fin.last _) else OrderHom.id

/-- It selects one interval of the last time. -/
theorem exists_topSelection :
    ∃ i, topSelection k n i 0 = topSelection k n i (Fin.last _) :=
  ⟨Fin.last (k + n), by simp [topSelection]⟩

/-- A map of parameters applied to the second entry is natural. -/
theorem snd_map_apply {N : ℕ} {X : Local.Diagram N} {S T : SSet.{0}} (f : S ⟶ T)
    {K : (Fin N → SimplexCategory)ᵒᵖ} {L L' : SimplexCategoryᵒᵖ} (a : L ⟶ L')
    (z : ((X ⋙ tensorRight S).obj K).obj L) :
    f.app L' (((X ⋙ tensorRight S).obj K).map a z).2 = T.map a (f.app L z.2) :=
  NatTrans.naturality_apply f a z.2

variable {L : SimplexCategoryᵒᵖ} (x : (smoothFrameSet k n : SSet.{0}).obj L)

/-- The top face of a cap has no critical points. -/
theorem isRegular_topFace : IsRegular (capFace x (topSelection k n)).toPBordSimplex := by
  let g : cellIndex (k + n + 1) (k + n + 1) ⟶ cellIndex (k + n + 1) (k + n + 1) :=
    fun i ↦ SimplexCategory.Hom.mk (topSelection k n i)
  refine capTang_mem_regularSub (K := op (cellIndex (k + n + 1) (k + n + 1))) (ULift.up g, x)
    ((mem_representableBoundaryPresheaf_iff _).2 ⟨Fin.last (k + n), fun hs ↦ ?_⟩)
  obtain ⟨y, hy⟩ := hs 0
  change topSelection k n (Fin.last (k + n)) y = 0 at hy
  simp [topSelection, capLengths_eq, Fin.ext_iff] at hy

/-- The middle of the top face is at height two. -/
theorem spanMiddle_topFace (s : ExtSimplex L.unop.len) :
    spanMiddle ((capFace x (topSelection k n)).I (lastBox (k + n))) s = 2 := by
  show ((standardIntervals (capLengths k n (Fin.last (k + n))) L.unop.len).a
      (topSelection k n (Fin.last (k + n)) 0) s +
    (standardIntervals (capLengths k n (Fin.last (k + n))) L.unop.len).b
      (topSelection k n (Fin.last (k + n)) (Fin.last _)) s) / 2 = 2
  simp [standardIntervals, topSelection, capLengths_eq]
  norm_num

variable {x} in
/-- The planes over mapped parameters are those over the family. -/
theorem capPlanesAlong_map {L' : SimplexCategoryᵒᵖ} (a : L ⟶ L')
    {x' : (smoothFrameSet k n : SSet.{0}).obj L'}
    (hx : x' = (smoothFrameSet k n : SSet.{0}).map a x)
    (q : ExtSimplex L'.unop.len × CapSphere n) :
    capPlanesAlong x ((extSimplexMap a.unop).prodMap (ContinuousMap.id _) q) =
      capPlanesAlong x' q := by
  subst hx
  rfl

variable {x} in
/-- Moving a point of the band over mapped parameters keeps its plane. -/
theorem pathStart_pathMap_capPlanes {L' : SimplexCategoryᵒᵖ} (a : L ⟶ L')
    {x' : (smoothFrameSet k n : SSet.{0}).obj L'}
    (h : ∀ q, capPlanesAlong x (((extSimplexMap a.unop).prodMap (ContinuousMap.id _)) q) =
      capPlanesAlong x' q) (w : Labels.PathSpace (capPlanesAlong x')) :
    pathStart (capPlanesAlong x)
        (pathMap ((extSimplexMap a.unop).prodMap (ContinuousMap.id (CapSphere n))) h w) =
      pathStart (capPlanesAlong x') w :=
  rfl

variable {x} in
/-- A point of the band over mapped parameters, as one over the family. -/
theorem pathMap_capPointLabel {L' : SimplexCategoryᵒᵖ} (a : L ⟶ L')
    {x' : (smoothFrameSet k n : SSet.{0}).obj L'}
    (hx : x' = (smoothFrameSet k n : SSet.{0}).map a x)
    (h : ∀ q, capPlanesAlong x (((extSimplexMap a.unop).prodMap (ContinuousMap.id _)) q) =
      capPlanesAlong x' q) {d : ExtSimplex L'.unop.len × CapSphere n}
    {d₂ : ExtSimplex L.unop.len × CapSphere n}
    (h₁ : d₂.1 = ExtSimplex.map a.unop.toOrderHom d.1) (h₂ : d₂.2 = d.2) :
    pathMap ((extSimplexMap a.unop).prodMap (ContinuousMap.id (CapSphere n))) h
        (capPointLabel x' d) = capPointLabel x d₂ := by
  subst hx
  rw [show d₂ = (ExtSimplex.map a.unop.toOrderHom d.1, d.2) from Prod.ext h₁ h₂]
  rfl

variable {x} in
/-- **Points of the top faces over mapped parameters have the same labels.** -/
theorem pathMap_topLabel {L' : SimplexCategoryᵒᵖ} (a : L ⟶ L')
    {x' : (smoothFrameSet k n : SSet.{0}).obj L'}
    (hx : x' = (smoothFrameSet k n : SSet.{0}).map a x)
    (h : ∀ q, capPlanesAlong x (((extSimplexMap a.unop).prodMap (ContinuousMap.id _)) q) =
      capPlanesAlong x' q)
    (q' : Labels.points (sliceBord (capFace x' (topSelection k n)).toPBordSimplex
      (isRegular_topFace x')).M)
    (q : Labels.points (sliceBord (capFace x (topSelection k n)).toPBordSimplex
      (isRegular_topFace x)).M)
    (hq : q.1 = (q'.1.1, ExtSimplex.map a.unop.toOrderHom q'.1.2)) :
    pathMap ((extSimplexMap a.unop).prodMap (ContinuousMap.id (CapSphere n))) h
        (capPointLabel x' (capDirection (isRegular_topFace x') exists_topSelection q')) =
      capPointLabel x (capDirection (isRegular_topFace x) exists_topSelection q) := by
  subst hx
  refine pathMap_capPointLabel a rfl h (congrArg Prod.snd hq) ?_
  obtain ⟨⟨v, s⟩, hv⟩ := q
  cases hq
  exact (capDirection_snd (isRegular_topFace x) exists_topSelection _).trans
    (capDirection_snd (isRegular_topFace _) exists_topSelection q').symm

section Faces

variable {p : Fin (n + 2)} {S : SSet.{0}} (ι : S ⟶ (rowFrameSet k (n + 1) p : SSet.{0}))
  {K : (Fin (k + (n + 1 + 1)) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}
  (z : (((shape (cubeFaces (k + n) cornerBoundary)).toDiagram ⋙ tensorRight S).obj K).obj L)

/-- The sheared frames of a simplex of parameters. -/
abbrev cutFrames : (smoothFrameSet k (n + 1) : SSet.{0}).obj L :=
  (ι ≫ shearedFrames p).app L z.2

/-- The frames follow maps of parameters. -/
theorem cutFrames_map {L' : SimplexCategoryᵒᵖ} (a : L ⟶ L') :
    cutFrames ι ((((shape (cubeFaces (k + n) cornerBoundary)).toDiagram ⋙
        tensorRight S).obj K).map a z) =
      (smoothFrameSet k (n + 1) : SSet.{0}).map a (cutFrames ι z) :=
  snd_map_apply (ι ≫ shearedFrames p) a z

/-- A face of the boundary. -/
abbrev cutFace : TangSimplex 0 k (n + 1 + 1) (fun i ↦ (K.unop i).len) L.unop.len :=
  (((regularCut ι).app K).app L z).1

/-- It has no critical points. -/
theorem isRegular_cutFace : IsRegular (cutFace ι z).toPBordSimplex :=
  (((regularCut ι).app K).app L z).2

/-- **A face with a point has its middle at height two.** -/
theorem spanMiddle_cutFace (hM : (cutFace ι z).M.Nonempty) (s : ExtSimplex L.unop.len) :
    spanMiddle ((cutFace ι z).I (lastBox (k + (n + 1)))) s = 2 := by
  have h := regularCut_top ι z hM
  simp only [spanMiddle]
  show ((if _ = k + n then cutLo ((z.1.1.unop (Fin.last (k + n + 1))).toOrderHom 0) else
      4 * (((z.1.1.unop (Fin.last (k + n + 1))).toOrderHom 0 : ℕ) : ℝ) - 3) +
    (if _ = k + n then cutHi ((z.1.1.unop (Fin.last (k + n + 1))).toOrderHom (Fin.last _)) else
      4 * (((z.1.1.unop (Fin.last (k + n + 1))).toOrderHom (Fin.last _) : ℕ) : ℝ) - 1)) / 2 = 2
  rw [if_neg (by simp [lastBox]), if_neg (by simp [lastBox]), h, h]
  norm_num

/-- **The slice of a face lies in that of the top face.** -/
theorem mem_sliceBord_topFace {y : Total 0 (k + (n + 1)) L.unop.len}
    (hy : y ∈ (sliceBord (cutFace ι z).toPBordSimplex (isRegular_cutFace ι z)).M) :
    y ∈ (sliceBord (capFace (cutFrames ι z) (topSelection k (n + 1))).toPBordSimplex
      (isRegular_topFace (cutFrames ι z))).M := by
  have hm := spanMiddle_cutFace ι z ⟨_, hy⟩ y.2.2
  obtain ⟨hbox, τ, hτ⟩ := (Sheet.mem_carrier_iff _).1 hy
  change Slices.atTime _ y ∈ (capFace (cutFrames ι z) (topSelection k (n + 1))).M
  have he : Slices.atTime (spanMiddle
        ((capFace (cutFrames ι z) (topSelection k (n + 1))).I (lastBox (k + (n + 1))))) y =
      Slices.atTime (spanMiddle ((cutFace ι z).I (lastBox (k + (n + 1))))) y := by
    simp only [Slices.atTime, spanMiddle_topFace, hm]
  rw [he]
  set q := Slices.atTime (spanMiddle ((cutFace ι z).I (lastBox (k + (n + 1))))) y with hq
  have hlast : q.2.1 (Fin.last _) = 2 := by simp [hq, Slices.atTime, hm]
  have hsum : 4 * ∑ c, frameDir (cutFrames ι z).1 q.2.2.1 τ c ^ 2 = 2 := by
    refine Eq.trans ?_ hlast
    refine Eq.trans ?_ ((congrFun hτ _).trans (Member.sheet_path_last _ _)).symm
    rfl
  have habs : ∀ c, |q.2.1 (Fin.castSucc c)| < 1 := fun c ↦ by
    rw [show q.2.1 (Fin.castSucc c) = frameDir (cutFrames ι z).1 q.2.2.1 τ c from
      (congrFun hτ _).trans (Member.sheet_path_castSucc _ _ _), ← sq_lt_one_iff_abs_lt_one]
    have := Finset.single_le_sum (f := fun c ↦ frameDir (cutFrames ι z).1 q.2.2.1 τ c ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ c)
    linarith
  have hin : q.2 ∈ boxFamily fun i ↦
      (standardIntervals (capLengths k (n + 1) i) L.unop.len).reindex
        (topSelection k (n + 1) i) := fun i ↦ by
    induction i using Fin.lastCases with
    | last =>
      change (standardIntervals _ L.unop.len).a (topSelection k (n + 1) (Fin.last _) 0) q.2.2 < _ ∧
        _ < (standardIntervals _ L.unop.len).b
          (topSelection k (n + 1) (Fin.last _) (Fin.last _)) q.2.2
      refine ⟨lt_of_lt_of_eq ?_ hlast.symm, hlast.le.trans_lt ?_⟩
      all_goals
        simp [standardIntervals, topSelection, capLengths_eq]
      all_goals norm_num
    | cast c =>
      change (standardIntervals _ L.unop.len).a (topSelection k (n + 1) (Fin.castSucc c) 0) q.2.2 <
          _ ∧
        _ < (standardIntervals _ L.unop.len).b
          (topSelection k (n + 1) (Fin.castSucc c) (Fin.last _)) q.2.2
      obtain ⟨h₁, h₂⟩ := abs_lt.1 (habs c)
      simp [standardIntervals, topSelection, capLengths_eq, Fin.castSucc_ne_last]
      constructor <;> linarith
  exact ⟨(Sheet.mem_carrier_iff _).2 ⟨boxFamily_reindex_subset _ _ hin, τ, hτ⟩, hin⟩

/-- The slice of a face in that of the top face. -/
def cutInTop : C(Labels.points (sliceBord (cutFace ι z).toPBordSimplex (isRegular_cutFace ι z)).M,
    Labels.points (sliceBord (capFace (cutFrames ι z) (topSelection k (n + 1))).toPBordSimplex
      (isRegular_topFace (cutFrames ι z))).M) where
  toFun q := ⟨q.1, mem_sliceBord_topFace ι z q.2⟩
  continuous_toFun := continuous_subtype_val.subtype_mk _

/-- **The labels of the slice are those of the top face.** -/
theorem sliceLabel_cutFace
    (q : Labels.points (sliceBord (cutFace ι z).toPBordSimplex (isRegular_cutFace ι z)).M) :
    (sliceSimplex (capFace (cutFrames ι z) (topSelection k (n + 1)))
        (isRegular_topFace (cutFrames ι z))).label (cutInTop ι z q) =
      (sliceSimplex (cutFace ι z) (isRegular_cutFace ι z)).label q := by
  have hm := spanMiddle_cutFace ι z ⟨_, q.2⟩ q.1.2
  refine congrArg (sliceLabel (Slices.range_inclTime 0 (k + (n + 1)))
    (Slices.norm_lastVec 0 (k + (n + 1)))) ?_
  have hv : (slicePoint (isRegular_topFace (cutFrames ι z)) (cutInTop ι z q)).1.1 =
      (slicePoint (isRegular_cutFace ι z) q).1.1 :=
    congrArg (fun c : ℝ ↦ inclTime 0 (k + (n + 1)) q.1.1 + c • Slices.lastVec 0 (k + (n + 1)))
      ((spanMiddle_topFace (cutFrames ι z) q.1.2).trans hm.symm)
  have key : ∀ t, ((capFace (cutFrames ι z) (topSelection k (n + 1))).framing q.1.2).toFun
      ⟨_, (slicePoint (isRegular_topFace (cutFrames ι z)) (cutInTop ι z q)).2⟩ t =
        ((cutFace ι z).framing q.1.2).toFun ⟨_, (slicePoint (isRegular_cutFace ι z) q).2⟩ t :=
    fun t ↦ by
      refine normalPlaneOf_congr (hL := Sheet.frame_injective _ _)
        (hL' := Sheet.frame_injective _ _) ?_
      exact congrArg (fun v : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + (n + 1) + 1)) ↦
        ((cutBowlFamily ι).member z.2).sheet.frame
          ((((cutBowlFamily ι).member z.2).sheet.coord (fun i ↦ v (Sum.inr i), q.1.2.1), q.1.2), t))
          hv
  exact Subtype.ext (Prod.ext (Subtype.ext (key 0)) (ContinuousMap.ext key))

/-- **The middle level of a face, labelled on the band.** -/
def cutProduct : LabelledSimplex (pathStart (capPlanesAlong (cutFrames ι z)))
    (fun i : Fin (k + (n + 1)) ↦ (K.unop i.castSucc).len) L.unop.len where
  toPBordSimplex := sliceBord (cutFace ι z).toPBordSimplex (isRegular_cutFace ι z)
  isSubmanifold := (sliceSimplex (cutFace ι z) (isRegular_cutFace ι z)).isSubmanifold
  label := (capPointLabel (cutFrames ι z)).comp
    ((capDirection (isRegular_topFace (cutFrames ι z)) exists_topSelection).comp (cutInTop ι z))
  toSubmodule_label q := by
    refine ((capProduct (cutFrames ι z) (isRegular_topFace (cutFrames ι z))
      exists_topSelection).toSubmodule_label (cutInTop ι z q)).trans ?_
    refine ((sliceSimplex (capFace (cutFrames ι z) (topSelection k (n + 1)))
      (isRegular_topFace (cutFrames ι z))).toSubmodule_label (cutInTop ι z q)).symm.trans ?_
    rw [sliceLabel_cutFace ι z q]
    exact (sliceSimplex (cutFace ι z) (isRegular_cutFace ι z)).toSubmodule_label q

/-- **It is received as the slice waiting for half of the time.** -/
theorem cutProduct_receive :
    LabelledSimplex.move (a' := labelPlane 0 k (n + 1))
        (((absorbPath (inclTime 0 (k + (n + 1))) (basePoint 0 k (n + 1 + 1))).comp
          (pathMap (π := capPlanesAlong (cutFrames ι z)) (π' := labelPlane 0 k (n + 1))
            (capBandLabel.comp (capBandMap (cutFrames ι z))) fun _ ↦ rfl)).comp ContinuousMap.snd)
        (fun _ _ ↦ slicedPlane_absorbPath _ _ _)
        (ContinuousMap.const _ (0 : I)) (cutProduct ι z) =
      LabelledSimplex.move ((delayLabel _ _).comp
          (ContinuousMap.prodMk (ContinuousMap.const _ 0) ContinuousMap.snd))
        (fun _ _ ↦ rfl) (ContinuousMap.const _ (0 : I))
        (sliceSimplex (cutFace ι z) (isRegular_cutFace ι z)) :=
  LabelledSimplex.ext_label rfl fun q hq _ ↦
    (absorbPath_withPath _ _ _).trans
      (congrArg (fun w ↦ delayLabel _ _ (0, w))
        ((sliceLabel_capFace (isRegular_topFace (cutFrames ι z)) exists_topSelection
          (cutInTop ι z ⟨q, hq⟩)).symm.trans (sliceLabel_cutFace ι z ⟨q, hq⟩)))

/-- **It commutes with maps of parameters.** -/
theorem cutProduct_spatial {L' : SimplexCategoryᵒᵖ} (a : L ⟶ L') :
    LabelledSimplex.move (a' := pathStart (capPlanesAlong (cutFrames ι z)))
        ((pathMap (π := capPlanesAlong (cutFrames ι
            ((((shape (cubeFaces (k + n) cornerBoundary)).toDiagram ⋙
              tensorRight S).obj K).map a z)))
          (π' := capPlanesAlong (cutFrames ι z))
          ((extSimplexMap a.unop).prodMap (ContinuousMap.id (CapSphere (n + 1))))
            (capPlanesAlong_map (x := cutFrames ι z) a (cutFrames_map ι z a))).comp
              ContinuousMap.snd)
        (fun _ w ↦ pathStart_pathMap_capPlanes a
          (capPlanesAlong_map (x := cutFrames ι z) a (cutFrames_map ι z a)) w)
        (ContinuousMap.const _ (0 : I))
        (cutProduct ι
          ((((shape (cubeFaces (k + n) cornerBoundary)).toDiagram ⋙
            tensorRight S).obj K).map a z)) =
      (cutProduct ι z).spatial a.unop.toOrderHom := by
  let z' := (((shape (cubeFaces (k + n) cornerBoundary)).toDiagram ⋙ tensorRight S).obj K).map a z
  have e : cutFace ι z' = (cutFace ι z).spatial a.unop.toOrderHom :=
    Slices.val_app_map (r := 0) (e := k) (n := n + 1) (regularCut ι) a z
  refine LabelledSimplex.ext_label ((sliceBord_congr e (isRegular_cutFace ι z')
    ((isRegular_cutFace ι z).spatial _)).trans rfl) fun q hq hq' ↦ ?_
  exact pathMap_topLabel (x := cutFrames ι z) a (cutFrames_map ι z a)
    (capPlanesAlong_map (x := cutFrames ι z) a (cutFrames_map ι z a)) (cutInTop ι z' ⟨q, hq⟩)
    (cutInTop ι z ⟨(q.1, ExtSimplex.map a.unop.toOrderHom q.2), hq'⟩) rfl

/-- **It commutes with selecting intervals.** -/
theorem cutProduct_reindex {K' : (Fin (k + (n + 1 + 1)) → SimplexCategory)ᵒᵖ} (a : K ⟶ K') :
    (cutProduct ι z).reindex (fun i ↦ (a.unop i.castSucc).toOrderHom) =
      cutProduct ι ((((shape (cubeFaces (k + n) cornerBoundary)).toDiagram ⋙
        tensorRight S).map a).app L z) := by
  let z' := (((shape (cubeFaces (k + n) cornerBoundary)).toDiagram ⋙ tensorRight S).map a).app L z
  have e : cutFace ι z' = (cutFace ι z).reindex fun i ↦ (a.unop i).toOrderHom :=
    Slices.val_map_app (r := 0) (e := k) (n := n + 1) (regularCut ι) a z
  have hid : (cutFace ι z).reindex (fun _ ↦ OrderHom.id) = cutFace ι z := TangSimplex.reindex_id _
  have h₁ : IsRegular ((cutFace ι z).reindex fun _ ↦ OrderHom.id).toPBordSimplex :=
    (isRegular_cutFace ι z).reindex _
  have h₂ := (isRegular_cutFace ι z).reindex fun i ↦ (a.unop i).toOrderHom
  have hb := sliceBord_reindex (τ := cutFace ι z) (fun _ ↦ OrderHom.id)
    (fun i ↦ (a.unop i).toOrderHom) h₁ h₂ fun q hq ↦
      keepsMiddles_regularCut ι a z ⟨q, hq.1⟩ q.2.2
  rw [sliceBord_congr hid h₁ (isRegular_cutFace ι z)] at hb
  refine LabelledSimplex.ext_label
    (hb.trans (sliceBord_congr e.symm h₂ (isRegular_cutFace ι z'))) fun q hq hq' ↦ ?_
  refine congrArg (capPointLabel (cutFrames ι z)) ?_
  exact congrArg (capDirection (isRegular_topFace (cutFrames ι z)) exists_topSelection)
    (Subtype.ext (show (cutInTop ι z ⟨q, hq.1⟩).1 = (cutInTop ι z' ⟨q, hq'⟩).1 from rfl))

end Faces

end TangleGeneral.Higher

end
