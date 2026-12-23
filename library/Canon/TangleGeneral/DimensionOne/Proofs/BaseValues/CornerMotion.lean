import Canon.TangleGeneral.DimensionOne.Proofs.BaseValues.AlignedClasses
import Canon.TangleGeneral.DimensionOne.Proofs.BaseValues.AlignedCornerGrid
import Canon.TangleGeneral.DimensionOne.Proofs.BaseValues.CornerEdges
import Canon.TangleGeneral.DimensionOne.Proofs.Halves.MirrorRowOld

/-!
# The corners of the old data of a based square

Old and mirrored old data which are read on the grid from the configurations of a based square at
an aligned turn, with the moving lower rows from its cap, have this based square as their corner
in the plane.

## Main results

* `TangleGeneral.DimensionOne.insertAt_cornerFamily_one`, `insertAt_cornerFamily_one_mirror`: at
  the end the slide is the grid.
* `TangleGeneral.DimensionOne.mk_toCorner_eq_of_motion`,
  `mk_shiftedCorner_eq_of_motion`: **the corners of both old data.**
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HigherCat HigherBord HigherTangle
open CobordismLow (Local.pairIndex Local.pairCorner Local.cornerBoundary Local.cornerBoundary_le)
open CobordismLow.Local (cornerVertices)
open CobordismGeneral.Generation (cubeBox cubeIndex cubeOld prefixVertices)
open TangleGeneral.Generation (forgetSign IsAligned axisStart signedTurnsVal)
open TangleGeneral.Local (insertAt)
open TangleGeneral.Values
open Canon (mapSpace)

noncomputable section

namespace TangleGeneral.DimensionOne

variable {j : ℕ}

section Faces

variable {K : (Fin (j + 2) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}
  (z : (((cube j).obj (shape Local.cornerBoundary).toDiagram).obj K).obj L)

/-- The faces over the boundary of the corner avoid the first cut and the last time. -/
theorem bounds_cornerToSwitch :
    (∀ x, 1 ≤ (((((cornerToSwitch j).app K).app L z).1.unop (cutAxis j).castSucc).toOrderHom x :
      ℕ)) ∧
      ∀ x, (((((cornerToSwitch j).app K).app L z).1.unop (Fin.last (j + 1))).toOrderHom x : ℕ) ≤
        1 := by
  obtain ⟨d', g, hv, -⟩ := exists_cube_face j (shape Local.cornerBoundary) cornerPart z
  obtain ⟨⟨⟨ha, hb⟩, -⟩, -⟩ :
      labelledFace (g.1 : op Local.pairIndex ⟶ d') ∈ Local.cornerBoundary := g.2
  refine ⟨fun x ↦ ?_, fun x ↦ ?_⟩
  · obtain ⟨y, hy⟩ := (hv 0 _).1 ⟨x, rfl⟩
    exact ((by decide : ∀ t : Fin 4, t ∈ ({1, 2, 3} : Finset (Fin 4)) → 1 ≤ (t : ℕ)) _
      (ha ((mem_labelledFace_iff g.1 0 _).2 ⟨y, rfl⟩))).trans_eq hy
  · obtain ⟨y, hy⟩ := (hv 1 _).1 ⟨x, rfl⟩
    exact hy.symm.trans_le ((by decide : ∀ t : Fin 3, t ∈ ({0, 1} : Finset (Fin 3)) → (t : ℕ) ≤ 1)
      _ (hb ((mem_labelledFace_iff g.1 1 _).2 ⟨y, rfl⟩)))

/-- The shifted boundary has the vertices shifted in the first direction of the plane. -/
theorem val_cornerBoundaryToGridMirror (i : Fin (j + 2)) (x) :
    (((((cornerBoundaryToGridMirror j).app K).app L z).1.unop i).toOrderHom x : ℕ) =
      (((((planeIndex j).map CobordismGeneral.Values.shiftVertices) i)).toOrderHom
        (((((cornerToSwitch j).app K).app L z).1.unop i).toOrderHom x) : ℕ) := by
  refine (val_cubeShapeIso j _ ((((cube j).map shiftedBoundary).app K).app L z) i x).trans ?_
  have h : (cube j).map shiftedBoundary ≫
        (cube j).map (shape (reflectFaces 0 gridOldFaces)).ι ≫
          (cubeCorep j Local.pairIndex).hom =
      (cube j).map (shape Local.cornerBoundary).ι ≫ (cubeCorep j Local.pairIndex).hom ≫
        mapSpace.corepMap ((planeIndex j).op.map CobordismGeneral.Values.shiftVertices.op) := by
    rw [← Values.cube_map_corepMap, ← Functor.map_comp_assoc, ← Functor.map_comp_assoc]
    rfl
  exact congrArg (fun t : op ((planeIndex j).obj Local.pairIndex) ⟶ K ↦
    ((t.unop i).toOrderHom x : ℕ)) (congr_hom_app_app h K L z)

end Faces

/-- The shift of the cuts, off the first, is one down. -/
theorem shiftCuts_add_one (y : Fin 4) (h : 1 ≤ (y : ℕ)) :
    ((CobordismGeneral.Values.shiftCuts.toOrderHom y : Fin 4) : ℕ) + 1 = y :=
  (by decide : ∀ y : Fin 4, 1 ≤ (y : ℕ) →
    ((CobordismGeneral.Values.shiftCuts.toOrderHom y : Fin 4) : ℕ) + 1 = y) y h

/-- **At the end the slide is the grid of the old data.** -/
theorem insertAt_cornerFamily_one (s : Bool) :
    insertAt _ (edgeVertex 1) ≫ cornerFamily (j := j) true s =
      cornerBoundaryToGrid j ≫ facesMember (endColours (true == s)) (basePlanes (j + 1) Bool)
        (cubeGridOld_le_gridPart j) :=
  diagram_hom_ext fun K M z ↦ (gridMember_eq_cornerSlide true s _
    ((((cornerToSwitch j).app K).app M z), _) (objEquiv_const M 1)
    (fun i _ x ↦ val_cubeShapeIso j _ z i x)
    (fun x ↦ (add_zero _).trans (val_cubeShapeIso j _ z _ x))
    (bounds_cornerToSwitch z).1 (bounds_cornerToSwitch z).2).symm

/-- **At the end the slide is the grid of the mirrored old data.** -/
theorem insertAt_cornerFamily_one_mirror (s : Bool) :
    insertAt _ (edgeVertex 1) ≫ cornerFamily (j := j) false s =
      cornerBoundaryToGridMirror j ≫ facesMember (endColours (false == s))
        (basePlanes (j + 1) Bool) (cubeGridMirrorOld_le_gridPart j) := by
  refine diagram_hom_ext fun K M z ↦ (gridMember_eq_cornerSlide false s _
    ((((cornerToSwitch j).app K).app M z), _) (objEquiv_const M 1) (fun i hi x ↦ ?_) (fun x ↦ ?_)
    (bounds_cornerToSwitch z).1 (bounds_cornerToSwitch z).2).symm
  · refine (val_cornerBoundaryToGridMirror z i x).trans ?_
    rcases Nat.lt_or_ge (i : ℕ) j with h | h
    · exact Values.val_planeIndex_map_far j _ i h _
    · have hi' : (i : ℕ) = j + 1 := by
        have := i.isLt
        omega
      have hy : ((((((cornerToSwitch j).app K).app M z).1.unop i).toOrderHom x : Fin _) : ℕ) <
          3 := by
        have := ((((((cornerToSwitch j).app K).app M z).1.unop i).toOrderHom x : Fin _)).isLt
        have h' : ((planeIndex j).obj Local.pairIndex i).len = 2 := by
          rw [Values.len_planeIndex, if_neg (by omega), if_neg (by omega)]
          rfl
        change _ < ((planeIndex j).obj Local.pairIndex i).len + 1 at this
        omega
      exact Values.val_planeIndex_map j _ i 1 hi' _ ⟨_, hy⟩ rfl
  · have hp := (bounds_cornerToSwitch z).1 x
    have hy : ((((((cornerToSwitch j).app K).app M z).1.unop (cutAxis j).castSucc).toOrderHom x :
        Fin _) : ℕ) < 4 := by
      have := ((((((cornerToSwitch j).app K).app M z).1.unop (cutAxis j).castSucc).toOrderHom x :
        Fin _)).isLt
      have h' : ((planeIndex j).obj Local.pairIndex (cutAxis j).castSucc).len = 3 := by
        rw [Values.len_planeIndex, if_neg (by simp), if_pos (by simp)]
        rfl
      change _ < ((planeIndex j).obj Local.pairIndex (cutAxis j).castSucc).len + 1 at this
      omega
    refine (congrArg (· + 1) ((val_cornerBoundaryToGridMirror z _ x).trans
      (Values.val_planeIndex_map j _ (cutAxis j).castSucc 0 rfl _ ⟨_, hy⟩ rfl))).trans ?_
    exact shiftCuts_add_one ⟨_, hy⟩ hp

/-- The box of the minimum in the row is the cell in the old data. -/
theorem extremumBox_lowerRow :
    extremumBox (cubeBox j rightInRow) ≫
        faceBox (prefixVertices j lowerRowVertices) (cubeLowerRow_mem j) =
      cornerCell j ≫ cornerInOld j := by
  rw [cornerCell_cornerInOld]
  refine (cancel_mono (shape (cubeOld j)).ι).1 ?_
  refine diagram_hom_ext fun K L g ↦ Quiver.Hom.unop_inj (funext fun i ↦
    SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun q ↦ ?_)))
  refine (congrArg (fun f : op (cubeIndex (j + 2)) ⟶ K ↦ prefixVertices j lowerRowVertices i
    (cubeBox j rightInRow i ((f.unop i).toOrderHom q)))
      (cellCornerMap_app (Generation.cellIndex_eq_cubeIndex j) g)).trans ?_
  exact lowerRow_rightInRow j i _

/-- The box of the minimum in the mirrored row is the cell in the mirrored old data. -/
theorem extremumBox_mirrorLowerRow :
    extremumBox (cubeBox j leftInRow) ≫
        faceBox (prefixVertices j mirrorLowerRowVertices) (cubeMirrorLowerRow_mem j) =
      cornerCell j ≫ cornerInMirrorOld j := by
  rw [cornerCell_cornerInMirrorOld]
  refine (cancel_mono (shape (cubeMirrorOld j)).ι).1 ?_
  refine diagram_hom_ext fun K L g ↦ Quiver.Hom.unop_inj (funext fun i ↦
    SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun q ↦ ?_)))
  refine (congrArg (fun f : op (cubeIndex (j + 2)) ⟶ K ↦ prefixVertices j mirrorLowerRowVertices i
    (cubeBox j leftInRow i ((f.unop i).toOrderHom q)))
      (cellCornerMap_app (Generation.cellIndex_eq_cubeIndex j) g)).trans ?_
  exact mirrorLowerRow_leftInRow j i _

section Based

variable {C : NUpleSimplicialSpace.{0} (j + 1 + (0 + 1))} (x : C.Obj) (a : (turns (j + 1)) _⦋0⦌)
  (ha : IsAligned (turnsOf a (ExtSimplex.vertex 0)))
  (w : (pullback (alignedBoundary x (startSign a) ≫
      basedShapeTrace (targetPlane (C : Local.Diagram (j + 2)) x)
        (targetPoint (C : Local.Diagram (j + 2)) x) cornerBase_le_boundary squareFace
          squareFace_mem)
      (basedFaceBoundary (targetPlane (C : Local.Diagram (j + 2)) x)
        (targetPoint (C : Local.Diagram (j + 2)) x) cornerBase_le_boundary squareFace
        squareFace_mem) : SSet.{0}) _⦋0⦌)
  (b : Bool)

/-- The signed lift of the capped configuration of a based square at an aligned turn. -/
abbrev basedLift : (pullback (forgetSign 0 (j + 1))
    (cappedTurn (j + 1) (Canon.InjectiveReplacement.obj C)) : SSet.{0}) _⦋0⦌ :=
  (signLift (cappedTurn (j + 1) _) b).app (op ⦋0⦌)
    ((turnCapped x (alignedBoundary x (startSign a)) a (alignedBoundary_square x a ha)).app _ w)

/-- The configuration of the based square with the turn. -/
theorem turnCapped_fst :
    turnCapped x (alignedBoundary x (startSign a)) a (alignedBoundary_square x a ha) ≫
        pullback.fst _ _ =
      pullback.fst _ _ ≫ CartesianMonoidalCategory.lift (SSet.const a) (pullback.fst _ _) := by
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ _) (pullback.lift_fst _ _ _)))))).trans ?_)
  refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (pullback.lift_fst _ _ _))))).trans ?_
  simp

/-- The cap of the based square with the turn. -/
theorem turnCapped_snd :
    turnCapped x (alignedBoundary x (startSign a)) a (alignedBoundary_square x a ha) ≫
        pullback.snd _ _ =
      pullback.snd _ _ ≫ squareToCell _ _ := by
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ _) (pullback.lift_snd _ _ _)))))).trans ?_)
  refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (pullback.lift_snd _ _ _))))).trans ?_
  simp

/-- Its values in two colours are those of the based square. -/
theorem twoColouredAt_basedLift :
    twoColouredAt (basedLift x a ha w b) = (pullback.fst _ _ ≫ configToColours _ x ≫
      constFibreι (timedEmpty (basePlanes (j + 1) Bool)) x).app _ w := by
  have h : turnCapped x (alignedBoundary x (startSign a)) a (alignedBoundary_square x a ha) ≫
      pullback.fst _ _ ≫ CartesianMonoidalCategory.snd _ _ ≫ twoColoured (j + 1) _ =
      pullback.fst _ _ ≫ configToColours _ x ≫
        constFibreι (timedEmpty (basePlanes (j + 1) Bool)) x := by
    rw [← Category.assoc, turnCapped_fst x a ha, Category.assoc,
      CartesianMonoidalCategory.lift_snd_assoc]
    exact congrArg (_ ≫ ·) (pullback.lift_fst _ _ _).symm
  have h' : signLift (cappedTurn (j + 1) (Canon.InjectiveReplacement.obj C)) b ≫
      pullback.snd _ _ = 𝟙 _ := pullback.lift_snd _ _ _
  refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋0⦌)) w)
  exact congrArg
    ((pullback.fst _ _ ≫ CartesianMonoidalCategory.snd _ _ ≫ twoColoured (j + 1) _).app (op ⦋0⦌))
    (ConcreteCategory.congr_hom (NatTrans.congr_app h' (op ⦋0⦌))
      ((turnCapped x (alignedBoundary x (startSign a)) a (alignedBoundary_square x a ha)).app _ w))

/-- Its cap is the based square. -/
theorem cap_basedLift :
    (pullback.snd (forgetSign 0 (j + 1)) _ ≫ pullback.snd _ _).app _ (basedLift x a ha w b) =
      (pullback.snd _ _ ≫ squareToCell _ _).app _ w := by
  have h' : signLift (cappedTurn (j + 1) (Canon.InjectiveReplacement.obj C)) b ≫
      pullback.snd _ _ = 𝟙 _ := pullback.lift_snd _ _ _
  refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app
    (turnCapped_snd x a ha) (op ⦋0⦌)) w)
  exact congrArg ((pullback.snd (extremumEnds (j + 1) (Canon.InjectiveReplacement.obj C) true)
    (cellCaps (j + 1) (Canon.InjectiveReplacement.obj C))).app (op ⦋0⦌))
    (ConcreteCategory.congr_hom (NatTrans.congr_app h' (op ⦋0⦌))
      ((turnCapped x (alignedBoundary x (startSign a)) a (alignedBoundary_square x a ha)).app _ w))

/-- Its turn is the given one with the sign `b`. -/
theorem turn_basedLift :
    (pullback.fst (forgetSign 0 (j + 1)) _).app _ (basedLift x a ha w b) =
      (withSign 0 (j + 1) b).app _ a := by
  have h : turnCapped x (alignedBoundary x (startSign a)) a (alignedBoundary_square x a ha) ≫
      cappedTurn (j + 1) _ = SSet.const a := by
    rw [cappedTurn, ← Category.assoc, turnCapped_fst x a ha, Category.assoc,
      CartesianMonoidalCategory.lift_fst, SSet.comp_const]
  have h' : signLift (cappedTurn (j + 1) (Canon.InjectiveReplacement.obj C)) b ≫
      pullback.fst _ _ = cappedTurn (j + 1) _ ≫ withSign 0 (j + 1) b := pullback.lift_fst _ _ _
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app h' (op ⦋0⦌))
      ((turnCapped x (alignedBoundary x (startSign a)) a (alignedBoundary_square x a ha)).app _
        w)).trans
    (congrArg ((withSign 0 (j + 1) b).app (op ⦋0⦌))
      ((ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋0⦌)) w).trans (by simp; rfl)))

/-- It lies over an aligned turn. -/
theorem isAligned_basedLift : IsAligned (signedTurnsVal
    ((pullback.fst (forgetSign 0 (j + 1)) _).app _ (basedLift x a ha w b))
    (ExtSimplex.vertex 0)).1 := by
  rw [turn_basedLift]
  exact ha

/-- The start of its turn. -/
theorem axisStart_basedLift : axisStart (signedTurnsVal
    ((pullback.fst (forgetSign 0 (j + 1)) _).app _ (basedLift x a ha w b))
    (ExtSimplex.vertex 0)).1 = signOf (startSign a) := by
  rw [turn_basedLift]
  change axisStart (turnsOf a (ExtSimplex.vertex 0)) =
    signOf (decide (0 < axisStart (turnsOf a (ExtSimplex.vertex 0))))
  rcases ha.1 with h | h <;> rw [h] <;> simp [signOf]

variable {g : (mapSpace (lowerFaces (j + 1)).toDiagram
    (Canon.InjectiveReplacement.obj (C : Local.Diagram (j + 2)))) _⦋0⦌}
  {G : (mapSpace (mapSpace.corep (op (rowIndex j)) ⋙ tensorRight (Δ[1] : SSet.{0}))
    (Canon.InjectiveReplacement.obj (C : Local.Diagram (j + 2)))) _⦋0⦌}

/-- **The corner of old data of a based square is the square in the plane.** -/
theorem mk_toCorner_eq_of_motion
    (hg : (mapSpace.precomp (facesShifted (halfLower (j + 1)).ι) _).app _ g =
      (shapeReading (forgetSign 0 (j + 1)) (Canon.InjectiveReplacement.obj C)
        (faceEnds (j + 1))).app _ (basedLift x a ha w b))
    (hcap : (mapSpace.precomp (lowerMinimum (j + 1)) _).app _ g =
      (pullback.snd (forgetSign 0 (j + 1)) _ ≫ pullback.snd _ _).app _ (basedLift x a ha w b))
    (hpart : (mapSpace.precomp
        (Functor.whiskerRight (shape (lowerRowFaces j)).ι (tensorRight Δ[1])) _).app _ G =
      (mapSpace.precomp (partMotion (isExtremumBox_rightInRow j) (startSign a) lowerRowFaces_le
        rightInRow_mem_lowerRowFaces_iff true) _).app _ g)
    (hbox : (mapSpace.precomp (extremumBox (cubeBox j rightInRow) ≫ insertAt _ (edgeVertex 0))
        _).app _ G = (mapSpace.precomp (lowerMinimum (j + 1)) _).app _ g)
    (o : (mapSpace (shape (cubeOld j)).toDiagram
      (Canon.InjectiveReplacement.obj (C : Local.Diagram (j + 2)))) _⦋0⦌)
    (ho₁ : (mapSpace.precomp (shapeMap (cubeGridOld_le j)) _).app _ o =
      (gridValue (endColours (startSign a)) (basePlanes (j + 1) Bool)).app _
        (twoColouredAt (basedLift x a ha w b)))
    (ho₂ : (mapSpace.precomp (faceBox (prefixVertices j lowerRowVertices) (cubeLowerRow_mem j))
        _).app _ o = (mapSpace.precomp (insertAt _ (edgeVertex 1)) _).app _ G) :
    SSet.π₀.mk ((toCorner (plane j _)).app (op ⦋0⦌)
        ((cubeReading j (cubeFaces_pairOld_le j) _).app (op ⦋0⦌) o)) =
      SSet.π₀.mk ((toBasedCorner x (alignedBoundary x (startSign a)) ≫ pullback.fst _ _ ≫
        mapSpace.postcomp _ (basedPlaneIncl j _ _)).app (op ⦋0⦌) w) := by
  rw [← NatTrans.comp_app_apply, cubeReading_toCorner, NatTrans.comp_app_apply]
  have e : startSign a = (true == startSign a) := by cases startSign a <;> rfl
  refine mk_cubeMaps_eq_of_motion x _ (isExtremumBox_rightInRow j) lowerRowFaces_le
    rightInRow_mem_lowerRowFaces_iff _ w (twoColouredAt_basedLift x a ha w b)
    (hcap.trans (cap_basedLift x a ha w b)) hg (isAligned_basedLift x a ha w b)
    (axisStart_basedLift x a ha w b) (G := G) (e ▸ hpart) hbox _ ?_ ?_
  · rw [← NatTrans.comp_app_apply, ← Canon.mapSpace.precomp_comp, cornerBoundary_cornerInOld,
      Canon.mapSpace.precomp_comp, NatTrans.comp_app_apply, ho₁, ← NatTrans.comp_app_apply,
      ← Canon.mapSpace.precomp_comp, insertAt_cornerFamily_one, ← e]
  · rw [← NatTrans.comp_app_apply, ← Canon.mapSpace.precomp_comp, ← extremumBox_lowerRow,
      Canon.mapSpace.precomp_comp, NatTrans.comp_app_apply, ho₂, ← NatTrans.comp_app_apply,
      ← Canon.mapSpace.precomp_comp]

/-- **The shifted corner of mirrored old data of a based square is the square in the plane.** -/
theorem mk_shiftedCorner_eq_of_motion
    (hg : (mapSpace.precomp (facesShifted (halfLower (j + 1)).ι) _).app _ g =
      (shapeReading (forgetSign 0 (j + 1)) (Canon.InjectiveReplacement.obj C)
        (faceEnds (j + 1))).app _ (basedLift x a ha w b))
    (hcap : (mapSpace.precomp (lowerMinimum (j + 1)) _).app _ g =
      (pullback.snd (forgetSign 0 (j + 1)) _ ≫ pullback.snd _ _).app _ (basedLift x a ha w b))
    (hpart : (mapSpace.precomp
        (Functor.whiskerRight (shape (mirrorLowerRowFaces j)).ι (tensorRight Δ[1])) _).app _ G =
      (mapSpace.precomp (partMotion (isExtremumBox_leftInRow j) (!(startSign a))
        mirrorLowerRowFaces_le leftInRow_mem_mirrorLowerRowFaces_iff true) _).app _ g)
    (hbox : (mapSpace.precomp (extremumBox (cubeBox j leftInRow) ≫ insertAt _ (edgeVertex 0))
        _).app _ G = (mapSpace.precomp (lowerMinimum (j + 1)) _).app _ g)
    (o : (mapSpace (shape (cubeMirrorOld j)).toDiagram
      (Canon.InjectiveReplacement.obj (C : Local.Diagram (j + 2)))) _⦋0⦌)
    (ho₁ : (mapSpace.precomp (shapeMap (cubeGridMirrorOld_le j)) _).app _ o =
      (mirrorGridValue (endColours (!(startSign a))) (basePlanes (j + 1) Bool)).app _
        (twoColouredAt (basedLift x a ha w b)))
    (ho₂ : (mapSpace.precomp (faceBox (prefixVertices j mirrorLowerRowVertices)
        (cubeMirrorLowerRow_mem j)) _).app _ o =
      (mapSpace.precomp (insertAt _ (edgeVertex 1)) _).app _ G) :
    SSet.π₀.mk ((mapSpace.precomp shiftedCornerOld (plane j _)).app (op ⦋0⦌)
        ((cubeReading j (CobordismGeneral.Generation.cubeFaces_le_cubeWith j
          reflectFaces_pairOld_le) _).app (op ⦋0⦌) o)) =
      SSet.π₀.mk ((toBasedCorner x (alignedBoundary x (startSign a)) ≫ pullback.fst _ _ ≫
        mapSpace.postcomp _ (basedPlaneIncl j _ _)).app (op ⦋0⦌) w) := by
  rw [← NatTrans.comp_app_apply, cubeReading_shiftedCornerOld, NatTrans.comp_app_apply]
  have e : (!(startSign a)) = (false == startSign a) := by cases startSign a <;> rfl
  refine mk_cubeMaps_eq_of_motion x _ (isExtremumBox_leftInRow j) mirrorLowerRowFaces_le
    leftInRow_mem_mirrorLowerRowFaces_iff _ w (twoColouredAt_basedLift x a ha w b)
    (hcap.trans (cap_basedLift x a ha w b)) hg (isAligned_basedLift x a ha w b)
    (axisStart_basedLift x a ha w b) (G := G) (e ▸ hpart) hbox _ ?_ ?_
  · rw [← NatTrans.comp_app_apply, ← Canon.mapSpace.precomp_comp, cornerBoundary_cornerInMirrorOld,
      Canon.mapSpace.precomp_comp, NatTrans.comp_app_apply, ho₁, ← NatTrans.comp_app_apply,
      ← Canon.mapSpace.precomp_comp, insertAt_cornerFamily_one_mirror, ← e]
  · rw [← NatTrans.comp_app_apply, ← Canon.mapSpace.precomp_comp, ← extremumBox_mirrorLowerRow,
      Canon.mapSpace.precomp_comp, NatTrans.comp_app_apply, ho₂, ← NatTrans.comp_app_apply,
      ← Canon.mapSpace.precomp_comp]

end Based

end TangleGeneral.DimensionOne
