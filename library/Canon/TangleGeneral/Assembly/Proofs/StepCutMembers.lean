import Canon.TangleGeneral.Assembly.Proofs.StepBandBoundary
import Canon.TangleGeneral.Assembly.Proofs.StepCornerLifts
import Canon.TangleGeneral.DimensionOne.Proofs.BaseValues.AlignedCornerGrid
import Canon.TangleGeneral.Higher.Proofs.Pairs.CutProduct

/-!
# The boundary of the corner with the middle cut, in the band with intervals

The bowls over sheared planes with the middle cut have, on the boundary of their corner, middle
levels in those of the upper faces of the caps.  So they give members of the band with intervals,
received as the straightened boundary, and on the sides of the square they are those of the caps.

## Main definitions

* `TangleGeneral.Higher.cutCube`: the bowls on the cube over the boundary of the corner.
* `TangleGeneral.Higher.cutBandMembers`: the members.
* `TangleGeneral.Higher.cutStraightening`: the straightening.

## Main results

* `TangleGeneral.Higher.cutBandMembers_receive`: they are received as the straight map.
* `TangleGeneral.Higher.cutBandMembers_sides`, `cutStraightening_sides`: **on the sides of the
  square they are those of the caps.**
* `TangleGeneral.Higher.cornerCell_cutCorner`: on the cell the caps with the middle cut are caps.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherBord HigherTangle
open HigherCat hiding cellIndex
open CobordismGeneral.Generation (cubeFaces cubePairIndex)
open CobordismLow.Local (pairCorner cornerBoundary cornerBoundary_le)
open TangleGeneral.Continuous
open TangleGeneral.Slices (IsRegular regularSub spanMiddle straightLevel_one KeepsMiddles straighten
  straightenEnd straightenEnd_app ι₁_straighten slicePoint)
open TangleGeneral.DimensionOne (suspTimed)
open TangleGeneral.Glued (elementDegree element elementMap diagonalMembers diagonalMembers_receive
  simplexOfParams)
open TangleGeneral.Local (prism Sub)
open TangleGeneral.Values (cube shape shapeMap cubeShapeIso cornerCell sidesInBoundary
  sidesInBoundary_ι faceTraceMap squareFace squareFace_mem)
open TangleGeneral.Labels (LabelledSimplex pathMap)
open scoped unitInterval

noncomputable section

namespace TangleGeneral.Values

variable {j : ℕ}

/-- **The vertices of the cell in the corner**: the two ends of the middle of the axis. -/
theorem val_cornerCell_cubeShapeIso {d : (Fin (j + 2) → SimplexCategory)ᵒᵖ}
    {l : SimplexCategoryᵒᵖ}
    (g : ((HigherCat.representable.{0} (HigherCat.cellIndex (j + 2) (j + 2))).obj d).obj l)
    (i : Fin (j + 2)) (q : Fin ((d.unop i).len + 1)) :
    ((((((cornerCell j ≫ (cubeShapeIso j pairCorner).hom).app d).app l g).1).unop
        i).toOrderHom q : ℕ) =
      if (i : ℕ) = j then 2 * (((g.down i).toOrderHom q : Fin _) : ℕ) + 1
      else ((g.down i).toOrderHom q : Fin _) := by
  have h := DimensionOne.cubeFace_eq_boxMap (j := j) squareFace squareFace_mem
    CobordismLow.Local.cornerVertices fun r y y' e ↦ by
      rw [DimensionOne.val_cornerVertices, ← e]
      fin_cases r <;> fin_cases y <;> rfl
  refine (congrArg (fun t : op (cubePairIndex j) ⟶ d ↦ ((t.unop i).toOrderHom q : ℕ))
    (ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app h d) l) g)).trans ?_
  change ((CobordismGeneral.Generation.cubeBox j CobordismLow.Local.cornerVertices i
    ((((ULift.down (α := d.unop ⟶ _) g) ≫
      eqToHom (Generation.cellIndex_eq_cubeIndex j)) i).toOrderHom q) : Fin _) : ℕ) = _
  have e : (((((ULift.down (α := d.unop ⟶ _) g) ≫
      eqToHom (Generation.cellIndex_eq_cubeIndex j)) i).toOrderHom q : Fin _) : ℕ) =
      ((g.down i).toOrderHom q : Fin _) := by
    change (((eqToHom (Generation.cellIndex_eq_cubeIndex j) : _ ⟶ _) i).toOrderHom
      (((ULift.down (α := d.unop ⟶ _) g) i).toOrderHom q) : ℕ) = _
    rw [Functor.eqToHom_proj]
    exact val_eqToHom _ _
  rw [← e]
  split_ifs with hi
  · rw [DimensionOne.val_cubeBox j _ i 0 (by simpa using hi)]
    exact (DimensionOne.val_cornerVertices 0 _).trans (if_pos rfl)
  · rcases lt_or_gt_of_ne hi with h' | h'
    · rw [DimensionOne.val_cubeBox_far j _ i h']
    · rw [DimensionOne.val_cubeBox j _ i 1 (by have := i.isLt; simp; omega)]
      exact (DimensionOne.val_cornerVertices 1 _).trans (if_neg (by decide))

end TangleGeneral.Values

namespace TangleGeneral.Glued

/-- Values on the diagonal over parameters which are those over labels agree. -/
theorem diagonalValue_comp {N : ℕ} {S T : SSet.{0}} {A A' : Local.Diagram N} (f : S ⟶ T)
    (D : (Functor.Elements T)ᵒᵖ ⥤ Local.Diagram N)
    (c' : ∀ (K : (Fin N → SimplexCategory)ᵒᵖ) (L : SimplexCategoryᵒᵖ),
      (A'.obj K).obj L → ∀ x : S.obj L,
        ((((CategoryOfElements.map f).op ⋙ D).obj (element x)).obj K).obj L)
    (c : ∀ (K : (Fin N → SimplexCategory)ᵒᵖ) (L : SimplexCategoryᵒᵖ),
      (A.obj K).obj L → ∀ x : T.obj L, ((D.obj (element x)).obj K).obj L)
    {M : SimplexCategoryᵒᵖ} (s : S.obj M) {K : (Fin N → SimplexCategory)ᵒᵖ}
    {L : SimplexCategoryᵒᵖ} (z : (A'.obj K).obj L) (y : (A.obj K).obj L) (θ : M ⟶ L)
    (h : c' K L z (S.map θ s) = c K L y (f.app L (S.map θ s))) :
    diagonalValue ((CategoryOfElements.map f).op ⋙ D) c' s z θ =
      diagonalValue D c (f.app M s) y θ := by
  rw [diagonalValue_eq D c y θ (NatTrans.naturality_apply f θ s).symm]
  exact congrArg _ h

/-- Equal composites take equal values. -/
theorem app_app_eq_of_comp_eq {N : ℕ} {A B B' C : Local.Diagram N} {f : A ⟶ B} {r : B ⟶ C}
    {g : A ⟶ B'} {r' : B' ⟶ C} (h : f ≫ r = g ≫ r') {K : (Fin N → SimplexCategory)ᵒᵖ}
    {L : SimplexCategoryᵒᵖ} (a : (A.obj K).obj L) :
    (r.app K).app L ((f.app K).app L a) = (r'.app K).app L ((g.app K).app L a) :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app h K) L) a

end TangleGeneral.Glued

namespace TangleGeneral.Higher

variable {k n : ℕ} {p : Fin (n + 2)} {S : SSet.{0}}
  (ι : S ⟶ (rowFrameSet k (n + 1) p : SSet.{0}))

/-- **On the cell the bowls with the middle cut are the caps.** -/
theorem cornerCell_cutTang :
    Functor.whiskerRight (cornerCell (k + n) ≫ (cubeShapeIso (k + n) pairCorner).hom)
        (tensorRight S) ≫ cutTang ι =
      Functor.whiskerLeft _ ((tensoringRight SSet.{0}).map (ι ≫ shearedFrames p)) ≫ capTang := by
  refine diagram_hom_ext fun K L z ↦ ?_
  refine Eq.trans ?_ (Higher.Sheet.tangle_reindex _ _ _).symm
  refine (Member.SameOn.refl _).tangle_eq (funext fun i ↦ ?_) _ _
  have hlen : capLengths k (n + 1) i = 1 := capLengths_eq i
  refine IntSimplex.ext (funext₂ fun x s ↦ ?_) (funext₂ fun x s ↦ ?_)
  all_goals
    let y : ℕ := ((z.1.down i).toOrderHom x : Fin _)
    let w : ℕ := (((((cornerCell (k + n) ≫ (cubeShapeIso (k + n) pairCorner).hom).app K).app L
      z.1).1.unop i).toOrderHom x : Fin _)
    have hy : y = 0 ∨ y = 1 := by
      have h := ((z.1.down i).toOrderHom x).isLt
      have e : (HigherCat.cellIndex (k + n + 2) (k + n + 2) i).len = 1 := by
        have := i.isLt
        simp [HigherCat.cellIndex, show (i : ℕ) < k + n + 2 from by omega]
      simp only [y]
      omega
    have hv : w = if (i : ℕ) = k + n then 2 * y + 1 else y :=
      Values.val_cornerCell_cubeShapeIso z.1 i x
  · change (if (i : ℕ) = k + n then cutLo w else 4 * (w : ℝ) - 3) = 4 * (y : ℝ) - 3
    rw [hv]
    split_ifs
    · rcases hy with e | e <;> norm_num [e, cutLo]
    · rfl
  · change (if (i : ℕ) = k + n then cutHi w else 4 * (w : ℝ) - 1) = 4 * (y : ℝ) - 1
    rw [hv]
    split_ifs
    · rcases hy with e | e <;> norm_num [e, cutHi]
    · rfl

/-- **With a mark they are the caps.** -/
theorem cornerCell_cutCorner (v : Mark k (n + 1)) :
    Functor.whiskerRight (cornerCell (k + n)) (tensorRight S) ≫
        Functor.whiskerRight (cubeShapeIso (k + n) pairCorner).hom (tensorRight S) ≫ cutCorner ι v =
      Functor.whiskerLeft _ ((tensoringRight SSet.{0}).map (ι ≫ shearedFrames p)) ≫
        (Sub.lift (capMap v) (markedPart k (n + 1) 1) fun z ↦ capMap_mem v z :
          Generation.cellWith (k + (n + 1)) (smoothFrameSet k (n + 1) : SSet.{0}) ⟶
            (markedPart k (n + 1) 1).toDiagram) := by
  refine (cancel_mono (markedPart k (n + 1) 1).ι).1 ?_
  exact congrArg (· ≫ constMark k (n + 1 + 1) v) (cornerCell_cutTang ι)

/-- **The bowls with the middle cut on the cube over the boundary of the corner.** -/
def cutCube : (cube (k + n)).obj (shape cornerBoundary).toDiagram ⋙ tensorRight S ⟶
    (regularSub 0 k (n + 1)).toDiagram :=
  Functor.whiskerRight (cubeShapeIso (k + n) cornerBoundary).hom (tensorRight S) ≫ regularCut ι

/-- Selections keep their middles. -/
theorem keepsMiddles_cutCube : KeepsMiddles (r := 0) (e := k) (n := n + 1) (cutCube ι) := by
  intro K K' L a z hM s
  exact keepsMiddles_regularCut ι a
    (((Functor.whiskerRight (cubeShapeIso (k + n) cornerBoundary).hom (tensorRight S)).app K).app
      L z)
    hM s

/-- With a mark they are the caps with the middle cut on the boundary of the corner. -/
theorem cutCube_corner (v : Mark k (n + 1)) :
    Functor.whiskerRight ((cube (k + n)).map (shapeMap cornerBoundary_le)) (tensorRight S) ≫
        Functor.whiskerRight (cubeShapeIso (k + n) pairCorner).hom (tensorRight S) ≫ cutCorner ι v =
      (cutCube ι ≫ regularToBottom v) ≫ Sub.homOfLE (monotone_markedPart (Nat.zero_le 1)) := by
  rw [← Category.assoc, ← Functor.whiskerRight_comp, Values.cubeShapeIso_shapeMap,
    Functor.whiskerRight_comp, Category.assoc, regularCut_corner]
  simp only [cutCube, Category.assoc]

/-- **On the sides of the square they are the boundary of the caps.** -/
theorem cutCube_sides :
    Functor.whiskerRight
        ((cube (k + n)).map (faceTraceMap cornerBoundary squareFace squareFace_mem))
        (tensorRight S) ≫ cutCube ι =
      (Functor.whiskerRight (sidesInBoundary (k + n)) (tensorRight S) ≫
        Functor.whiskerLeft _ ((tensoringRight SSet.{0}).map (ι ≫ shearedFrames p))) ≫
          regularBoundary k (n + 1) := by
  refine (cancel_mono (regularSub 0 k (n + 1)).ι).1 ?_
  have hb : (cube (k + n)).map (faceTraceMap cornerBoundary squareFace squareFace_mem) ≫
      (cube (k + n)).map (shapeMap cornerBoundary_le) ≫ (cubeShapeIso (k + n) pairCorner).hom =
      sidesInBoundary (k + n) ≫ HigherCat.representableBoundaryι _ ≫ cornerCell (k + n) ≫
        (cubeShapeIso (k + n) pairCorner).hom := by
    rw [← Category.assoc (sidesInBoundary _), sidesInBoundary_ι, Category.assoc,
      ← Category.assoc, ← Functor.map_comp]
    simp only [cornerCell, Category.assoc, Iso.inv_hom_id_assoc, ← Functor.map_comp_assoc]
    rfl
  calc _ = Functor.whiskerRight ((cube (k + n)).map (faceTraceMap cornerBoundary squareFace
          squareFace_mem) ≫ (cube (k + n)).map (shapeMap cornerBoundary_le) ≫
            (cubeShapeIso (k + n) pairCorner).hom) (tensorRight S) ≫ cutTang ι := by
        rw [Values.cubeShapeIso_shapeMap]
        rfl
    _ = Functor.whiskerRight (sidesInBoundary (k + n) ≫ HigherCat.representableBoundaryι _)
          (tensorRight S) ≫ Functor.whiskerRight
            (cornerCell (k + n) ≫ (cubeShapeIso (k + n) pairCorner).hom) (tensorRight S) ≫
              cutTang ι := by
        rw [hb, ← Category.assoc (Functor.whiskerRight _ _), ← Functor.whiskerRight_comp]
        simp only [Category.assoc]
    _ = _ := by
        rw [cornerCell_cutTang]
        rfl

/-! ### The members -/

variable {K : (Fin (k + (n + 1 + 1)) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}
  (z : (((cube (k + n)).obj (shape cornerBoundary).toDiagram).obj K).obj L) (s : S.obj L)

/-- A simplex of the cube over the boundary with a parameter, on the shape of its faces. -/
abbrev cutPair : (((shape (cubeFaces (k + n) cornerBoundary)).toDiagram ⋙ tensorRight S).obj
    K).obj L :=
  ((((cubeShapeIso (k + n) cornerBoundary).hom).app K).app L z, s)

/-- **Over a face of a cap the product is that of the face.** -/
theorem cutProduct_capFace
    (w : (((shape (cubeFaces (k + n) cornerBoundary)).toDiagram ⋙ tensorRight S).obj K).obj L)
    {g : ∀ i : Fin (k + (n + 1 + 1)), Fin ((K.unop i).len + 1) →o Fin (capLengths k (n + 1) i + 1)}
    (e : cutFace ι w = capFace (cutFrames ι w) g)
    (hσ : IsRegular (capFace (cutFrames ι w) g).toPBordSimplex)
    (hg : ∃ i, g i 0 = g i (Fin.last _)) :
    cutProduct ι w = capProduct (cutFrames ι w) hσ hg := by
  refine LabelledSimplex.ext_label (sliceBord_congr e (isRegular_cutFace ι w) hσ)
    fun q hq hq' ↦ congrArg (capPointLabel (cutFrames ι w)) ?_
  exact Prod.ext (capDirection_fst hσ hg ⟨q, hq'⟩).symm
    ((capDirection_snd (isRegular_topFace (cutFrames ι w)) exists_topSelection
      (cutInTop ι w ⟨q, hq⟩)).trans (capDirection_snd hσ hg ⟨q, hq'⟩).symm)

/-- The member of a face of the boundary with a parameter. -/
def cutFaceMember
    (y : ((shape (cubeFaces (k + n) cornerBoundary)).toDiagram.obj K).obj L) (s : S.obj L) :
    ((((CategoryOfElements.map (ι ≫ shearedFrames p)).op ⋙
      timedBandLabels (k := k) (n := n + 1) (smoothFrameSet k (n + 1)).ι capBandPlanes).obj
        (element s)).obj K).obj L :=
  (cutProduct ι (y, s), (cutFace ι (y, s)).I (Fin.last (k + (n + 1))))

/-- **The member of a simplex of the boundary of the corner in the band.** -/
abbrev cutBandMember :
    ((((CategoryOfElements.map (ι ≫ shearedFrames p)).op ⋙
      timedBandLabels (k := k) (n := n + 1) (smoothFrameSet k (n + 1)).ι capBandPlanes).obj
        (element s)).obj K).obj L :=
  cutFaceMember ι (((cubeShapeIso (k + n) cornerBoundary).hom.app K).app L z) s

/-- The band moved along a map of parameters. -/
theorem timedBand_map_eq {L' : SimplexCategoryᵒᵖ} (a : L ⟶ L')
    {x : (smoothFrameSet k n : SSet.{0}).obj L} {x' : (smoothFrameSet k n : SSet.{0}).obj L'}
    (hx : (smoothFrameSet k n : SSet.{0}).map a x = x')
    {K : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ}
    (u : LabelledSimplex (Labels.pathStart (capPlanesAlong x'))
      (fun i : Fin (k + n) ↦ (K.unop i.castSucc).len) L'.unop.len)
    (J : IntSimplex (K.unop (Fin.last (k + n))).len L'.unop.len)
    (h : ∀ q, capPlanesAlong x ((extSimplexMap a.unop).prodMap (ContinuousMap.id _) q) =
      capPlanesAlong x' q) :
    (((timedBandLabels (k := k) (n := n) (smoothFrameSet k n).ι capBandPlanes).map
        (elementMap a hx)).app K).app L' (u, J) =
      (LabelledSimplex.move (a' := Labels.pathStart (capPlanesAlong x))
        ((pathMap (π := capPlanesAlong x') (π' := capPlanesAlong x)
          ((extSimplexMap a.unop).prodMap (ContinuousMap.id (CapSphere n))) h).comp
            ContinuousMap.snd)
        (fun _ w ↦ pathStart_pathMap_capPlanes a h w) (ContinuousMap.const _ (0 : I)) u, J) := by
  subst hx
  rfl

omit z in
/-- The member of a face commutes with maps of parameters. -/
theorem cutFaceMember_map
    (y : ((shape (cubeFaces (k + n) cornerBoundary)).toDiagram.obj K).obj L)
    {L' : SimplexCategoryᵒᵖ} (a : L ⟶ L') :
    ((((CategoryOfElements.map (ι ≫ shearedFrames p)).op ⋙
      timedBandLabels (k := k) (n := n + 1) (smoothFrameSet k (n + 1)).ι capBandPlanes).obj
        (element s)).obj K).map a (cutFaceMember ι y s) =
      ((((CategoryOfElements.map (ι ≫ shearedFrames p)).op ⋙
        timedBandLabels (k := k) (n := n + 1) (smoothFrameSet k (n + 1)).ι capBandPlanes).map
          (elementMap a rfl)).app K).app L' (cutFaceMember ι
        (((shape (cubeFaces (k + n) cornerBoundary)).toDiagram.obj K).map a y) (S.map a s)) := by
  let w : (((shape (cubeFaces (k + n) cornerBoundary)).toDiagram ⋙ tensorRight S).obj K).obj L :=
    (y, s)
  let w' := (((shape (cubeFaces (k + n) cornerBoundary)).toDiagram ⋙ tensorRight S).obj K).map a w
  have hx := (cutFrames_map ι w a).symm
  have e : cutFace ι w' = (cutFace ι w).spatial a.unop.toOrderHom :=
    Slices.val_app_map (r := 0) (e := k) (n := n + 1) (regularCut ι) a w
  refine Eq.trans ?_ (timedBand_map_eq (n := n + 1) a hx (cutProduct ι w')
    ((cutFace ι w').I (Fin.last (k + (n + 1))))
    (capPlanesAlong_map (x := cutFrames ι w) a (cutFrames_map ι w a))).symm
  exact Prod.ext (cutProduct_spatial ι w a).symm
    (congrArg (fun τ : TangSimplex 0 k (n + 1 + 1) _ _ ↦ τ.I (Fin.last (k + (n + 1)))) e).symm

omit z in
/-- The member of a face commutes with selections of intervals. -/
theorem cutFaceMember_reindex
    (y : ((shape (cubeFaces (k + n) cornerBoundary)).toDiagram.obj K).obj L)
    {K' : (Fin (k + (n + 1 + 1)) → SimplexCategory)ᵒᵖ} (g : K ⟶ K') :
    ((((CategoryOfElements.map (ι ≫ shearedFrames p)).op ⋙
      timedBandLabels (k := k) (n := n + 1) (smoothFrameSet k (n + 1)).ι capBandPlanes).obj
        (element s)).map g).app L (cutFaceMember ι y s) =
      cutFaceMember ι
        (((shape (cubeFaces (k + n) cornerBoundary)).toDiagram.map g).app L y) s := by
  let w : (((shape (cubeFaces (k + n) cornerBoundary)).toDiagram ⋙ tensorRight S).obj K).obj L :=
    (y, s)
  let w' := (((shape (cubeFaces (k + n) cornerBoundary)).toDiagram ⋙ tensorRight S).map g).app L w
  have e : cutFace ι w' = (cutFace ι w).reindex fun i ↦ (g.unop i).toOrderHom :=
    Slices.val_map_app (r := 0) (e := k) (n := n + 1) (regularCut ι) g w
  exact Prod.ext (cutProduct_reindex ι w g)
    (congrArg (fun τ : TangSimplex 0 k (n + 1 + 1) _ _ ↦ τ.I (Fin.last (k + (n + 1)))) e).symm

/-- The member commutes with maps of parameters. -/
theorem cutBandMember_map {L' : SimplexCategoryᵒᵖ} (a : L ⟶ L') :
    ((((CategoryOfElements.map (ι ≫ shearedFrames p)).op ⋙
      timedBandLabels (k := k) (n := n + 1) (smoothFrameSet k (n + 1)).ι capBandPlanes).obj
        (element s)).obj K).map a (cutBandMember ι z s) =
      ((((CategoryOfElements.map (ι ≫ shearedFrames p)).op ⋙
        timedBandLabels (k := k) (n := n + 1) (smoothFrameSet k (n + 1)).ι capBandPlanes).map
          (elementMap a rfl)).app K).app L' (cutBandMember ι
        ((((cube (k + n)).obj (shape cornerBoundary).toDiagram).obj K).map a z) (S.map a s)) :=
  (cutFaceMember_map ι s _ a).trans (congrArg (fun y ↦
    ((((CategoryOfElements.map (ι ≫ shearedFrames p)).op ⋙
      timedBandLabels (k := k) (n := n + 1) (smoothFrameSet k (n + 1)).ι capBandPlanes).map
        (elementMap a rfl)).app K).app L' (cutFaceMember ι y (S.map a s)))
    (NatTrans.naturality_apply ((cubeShapeIso (k + n) cornerBoundary).hom.app K) a z).symm)

/-- It commutes with selections of intervals. -/
theorem cutBandMember_reindex {K' : (Fin (k + (n + 1 + 1)) → SimplexCategory)ᵒᵖ} (g : K ⟶ K') :
    ((((CategoryOfElements.map (ι ≫ shearedFrames p)).op ⋙
      timedBandLabels (k := k) (n := n + 1) (smoothFrameSet k (n + 1)).ι capBandPlanes).obj
        (element s)).map g).app L (cutBandMember ι z s) =
      cutBandMember ι
        ((((cube (k + n)).obj (shape cornerBoundary).toDiagram).map g).app L z) s :=
  (cutFaceMember_reindex ι s _ g).trans (congrArg (fun y ↦ cutFaceMember ι y s)
    (ConcreteCategory.congr_hom (NatTrans.congr_app
      ((cubeShapeIso (k + n) cornerBoundary).hom.naturality g) L) z).symm)

omit s z in
/-- **The members of the boundary of the corner with the middle cut.** -/
def cutBandMembers :
    elementDegree S ⋙ prism ((cube (k + n)).obj (shape cornerBoundary).toDiagram) ⟶
      (CategoryOfElements.map (ι ≫ shearedFrames p)).op ⋙
        timedBandLabels (k := k) (n := n + 1) (smoothFrameSet k (n + 1)).ι capBandPlanes :=
  diagonalMembers _ (fun _ _ z s ↦ cutBandMember ι z s)
    (fun _ _ _ a z s ↦ cutBandMember_map ι z s a) fun g _ z s ↦ cutBandMember_reindex ι z s g

/-- The slices receive the member as the last stage of straightening. -/
theorem cutBandMember_susp :
    (((suspTimed k (n + 1)).app K).app L
      (LabelledSimplex.move (a' := Slices.labelPlane 0 k (n + 1))
          (((Slices.absorbPath (Slices.inclTime 0 (k + (n + 1))) (basePoint 0 k (n + 1 + 1))).comp
            (pathMap (π := capPlanesAlong (cutFrames ι (cutPair z s)))
              (π' := Slices.labelPlane 0 k (n + 1))
              (capBandLabel.comp (capBandMap (cutFrames ι (cutPair z s)))) fun _ ↦ rfl)).comp
                ContinuousMap.snd)
          (fun _ _ ↦ Slices.slicedPlane_absorbPath _ _ _)
          (ContinuousMap.const _ (0 : I)) (cutBandMember ι z s).1, (cutBandMember ι z s).2)).1 =
      Slices.straightLevel (cutFace ι (cutPair z s)) (isRegular_cutFace ι (cutPair z s))
        fun _ ↦ 1 := by
  refine Eq.trans ?_ (straightLevel_one (cutFace ι (cutPair z s))
    (isRegular_cutFace ι (cutPair z s))).symm
  exact congrArg (fun τ ↦ Slices.suspLabelledSimplex (K := fun i ↦ (K.unop i).len)
    (Slices.labelPath (Slices.inclTime 0 (k + (n + 1))) (basePoint 0 k (n + 1 + 1)))
      Slices.labelPath_start Slices.labelPath_end τ
        ((cutFace ι (cutPair z s)).I (Fin.last (k + (n + 1)))))
    (cutProduct_receive ι (cutPair z s))

omit z s in
/-- **They are received as the straight map.** -/
theorem cutBandMembers_receive (v : Mark k (n + 1)) (l : SimplexCategory) (s : S.obj (op l)) :
    (cutBandMembers ι).app (element s) ≫
        (timedBandReceive (k := k) (n := n + 1) (smoothFrameSet k (n + 1)).ι capBandPlanes v
          capBandLabel fun _ ↦ rfl).app (element ((ι ≫ shearedFrames p).app (op l) s)) =
      simplexOfParams _ s ≫
        (straightenEnd (r := 0) (e := k) (n := n + 1) (cutCube ι) (keepsMiddles_cutCube ι) ≫
          regularToBottom v :
          (cube (k + n)).obj (shape cornerBoundary).toDiagram ⋙ tensorRight S ⟶
            (markedPart k (n + 1) 0).toDiagram) := by
  refine diagonalMembers_receive _ _ _ _
    (Functor.whiskerLeft (CategoryOfElements.map (ι ≫ shearedFrames p)).op
      (timedBandReceive (k := k) (n := n + 1) (smoothFrameSet k (n + 1)).ι capBandPlanes v
        capBandLabel fun _ ↦ rfl)) _ (fun K L z s ↦ ?_) l s
  refine congrArg (((regularToBottom v).app K).app L) (Subtype.ext ?_)
  refine Eq.trans ?_ ((cutBandMember_susp ι z s).trans (straightenEnd_app (r := 0) (e := k)
    (n := n + 1) (cutCube ι) (keepsMiddles_cutCube ι) (z, s)).symm)
  exact congrArg (fun τ ↦ (((suspTimed k (n + 1)).app K).app L (τ, (cutBandMember ι z s).2)).1)
    (LabelledSimplex.ext_label rfl fun _ _ _ ↦ rfl)

omit z s in
/-- Where the bowls along a map are caps along another, so is each face. -/
theorem cutFace_eq_boundaryFace {A : Local.Diagram (k + (n + 1 + 1))}
    (f : A ⟶ (shape (cubeFaces (k + n) cornerBoundary)).toDiagram)
    (g : A ⟶ HigherCat.representableBoundary (HigherCat.cellIndex (k + n + 2) (k + n + 2)))
    (h : Functor.whiskerRight f (tensorRight S) ≫ regularCut ι =
      (Functor.whiskerRight g (tensorRight S) ≫
        Functor.whiskerLeft _ ((tensoringRight SSet.{0}).map (ι ≫ shearedFrames p))) ≫
          regularBoundary k (n + 1))
    (a : (A.obj K).obj L) (x : S.obj L) :
    cutFace ι ((f.app K).app L a, x) = boundaryFace (k := k) (n := n + 1)
      (boundaryAt ((g.app K).app L a) (cutFrames ι ((f.app K).app L a, x))) :=
  let u : ((A ⋙ tensorRight S).obj K).obj L := (a, x)
  let z₁ : ((Generation.cellBoundaryWith (k + (n + 1))
      (smoothFrameSet k (n + 1) : SSet.{0})).obj K).obj L :=
    boundaryAt (k := k) (n := n + 1) ((g.app K).app L a) (cutFrames ι ((f.app K).app L a, x))
  let m := Functor.whiskerRight g (tensorRight S) ≫
    Functor.whiskerLeft _ ((tensoringRight SSet.{0}).map (ι ≫ shearedFrames p))
  let v : (((shape (cubeFaces (k + n) cornerBoundary)).toDiagram ⋙ tensorRight S).obj K).obj L :=
    ((f.app K).app L a, x)
  have hv : ((Functor.whiskerRight f (tensorRight S)).app K).app L u = v := rfl
  have hz : (m.app K).app L u = z₁ := rfl
  congrArg Subtype.val ((congrArg _ hv).symm.trans
    ((Glued.app_app_eq_of_comp_eq h u).trans (congrArg _ hz)))

omit z s in
/-- **On the sides of the square the members are those of the caps.** -/
theorem cutBandMembers_sides (L : SimplexCategoryᵒᵖ) (s : S.obj L) :
    Functor.whiskerRight ((cube (k + n)).map
        (faceTraceMap cornerBoundary squareFace squareFace_mem))
          (tensorRight (SSet.stdSimplex.obj L.unop)) ≫ (cutBandMembers ι).app (element s) =
      Functor.whiskerRight (sidesInBoundary (k + n)) (tensorRight (SSet.stdSimplex.obj L.unop)) ≫
        (capBoundaryMembers k (n + 1)).app (element ((ι ≫ shearedFrames p).app L s)) := by
  refine diagram_hom_ext fun K M z ↦ ?_
  let θ := (SSet.stdSimplex.objEquiv z.2).op
  let y := ((sidesInBoundary (k + n)).app K).app M z.1
  refine Glued.diagonalValue_comp (N := k + n + 2) (ι ≫ shearedFrames p)
    (timedBandLabels (k := k) (n := n + 1) (smoothFrameSet k (n + 1)).ι capBandPlanes)
    (fun _ _ z s ↦ cutBandMember ι z s) (fun _ _ z x ↦ capBandMember (k := k) (n := n + 1) z x) s
    ((((cube (k + n)).map (faceTraceMap cornerBoundary squareFace squareFace_mem)).app K).app M z.1)
    y θ ?_
  let w := (((cube (k + n)).map (faceTraceMap cornerBoundary squareFace squareFace_mem)).app
    K).app M z.1
  have h : Functor.whiskerRight ((cube (k + n)).map (faceTraceMap cornerBoundary squareFace
      squareFace_mem) ≫ (cubeShapeIso (k + n) cornerBoundary).hom) (tensorRight S) ≫
        regularCut ι =
      (Functor.whiskerRight (sidesInBoundary (k + n)) (tensorRight S) ≫
        Functor.whiskerLeft _ ((tensoringRight SSet.{0}).map (ι ≫ shearedFrames p))) ≫
          regularBoundary k (n + 1) :=
    (congrArg (· ≫ regularCut ι) (Functor.whiskerRight_comp _ _ _)).trans
      ((Category.assoc _ _ _).trans (cutCube_sides ι))
  have e : cutFace ι (cutPair w (S.map θ s)) = boundaryFace (k := k) (n := n + 1)
      (boundaryAt y (cutFrames ι (cutPair w (S.map θ s)))) :=
    cutFace_eq_boundaryFace ι _ _ h z.1 (S.map θ s)
  exact Prod.ext (cutProduct_capFace ι _ e _ _)
    (congrArg (fun τ : TangSimplex 0 k (n + 1 + 1) _ _ ↦ τ.I (Fin.last (k + (n + 1)))) e)

/-! ### The straightening -/

omit z s in
/-- **The straightening of the boundary of the corner.** -/
def cutStraightening :
    ((cube (k + n)).obj (shape cornerBoundary).toDiagram ⋙ tensorRight S) ⋙
      tensorRight (Δ[1] : SSet.{0}) ⟶ (regularSub 0 k (n + 1)).toDiagram :=
  straighten (r := 0) (e := k) (n := n + 1) (cutCube ι) (keepsMiddles_cutCube ι)

omit z s in
/-- **On the sides of the square it is that of the caps.** -/
theorem cutStraightening_sides :
    Functor.whiskerRight (Functor.whiskerRight ((cube (k + n)).map
        (faceTraceMap cornerBoundary squareFace squareFace_mem)) (tensorRight S))
          (tensorRight (Δ[1] : SSet.{0})) ≫ cutStraightening ι =
      Functor.whiskerRight (Functor.whiskerRight (sidesInBoundary (k + n)) (tensorRight S) ≫
        Functor.whiskerLeft _ ((tensoringRight SSet.{0}).map (ι ≫ shearedFrames p)))
          (tensorRight (Δ[1] : SSet.{0})) ≫ straightBoundary k (n + 1) := by
  let a := Functor.whiskerRight (sidesInBoundary (k + n)) (tensorRight S) ≫
    Functor.whiskerLeft _ ((tensoringRight SSet.{0}).map (ι ≫ shearedFrames p))
  have h : KeepsMiddles (r := 0) (e := k) (n := n + 1) (a ≫ regularBoundary k (n + 1)) :=
    fun {K K' L} g z hM s ↦
      keepsMiddles_regularBoundary g ((a.app K).app L z) hM s
  refine (Slices.whiskerRight_straighten (r := 0) (e := k) (n := n + 1) (cutCube ι) _
    (cutCube_sides ι) (keepsMiddles_cutCube ι) h).trans ?_
  exact (Slices.whiskerRight_straighten (r := 0) (e := k) (n := n + 1)
    (regularBoundary k (n + 1)) a rfl keepsMiddles_regularBoundary h).symm

end TangleGeneral.Higher
