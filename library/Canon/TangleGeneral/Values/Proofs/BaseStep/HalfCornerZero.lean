import Canon.TangleGeneral.Values.Proofs.BaseStep.HalfCorner

/-!
# Corners of theories on the lower half of the circle

In dimension zero the corner of the lower hemisphere has the lower half of the split circle as
square and the doubly split middle face as triangle.  So a corner over the triangle of the band
with the value at the lower half as square is, in the truncation, the image of that corner, and so
a universal cap.

## Main results

* `TangleGeneral.Values.hemisphereCorner_zero_square`, `hemisphereCorner_zero_triangle`
* `TangleGeneral.Values.mk_mem_capClasses_lowerCornerZero`: **the membership in dimension zero.**
-/

open CategoryTheory Simplicial Opposite Limits HigherCat HigherBord HigherTangle
open TangleGeneral.Labels TangleGeneral.Slices
open CobordismLow.Local (pairIndex pairCorner cornerBoundary cornerBoundary_le)
open CobordismLow.DimensionTwo (DualPart.cellIndex)
open Canon (mapSpace)

noncomputable section

namespace TangleGeneral.Values

variable {c : ℕ}

/-- The value of the corner of the hemisphere at a face is the tangle there. -/
theorem faceValue_hemisphereCorner_zero {J : (Fin 2 → SimplexCategory)ᵒᵖ} (g : op pairIndex ⟶ J)
    (h : labelledFace g ∈ pairCorner) :
    faceValue (mapSpace.ofHom (hemisphereCorner c 0)) g h =
      Bowl.tangle (isClearAt_blendBowl (c := c) (m := 0) (l := 0) (fun _ ↦ 1) g h) :=
  ConcreteCategory.congr_hom (((halfPlane c 0).obj J).map_id (op ⦋0⦌)) _

/-- **Its square is the lower half of the circle.** -/
theorem hemisphereCorner_zero_square :
    faceValue (mapSpace.ofHom (hemisphereCorner c 0)) squareFace squareFace_mem =
      southSquareZero c := by
  rw [faceValue_hemisphereCorner_zero]
  refine Subtype.ext ?_
  change Bowl.simplex hemisphereBowl _ _ = LabelledSimplex.reindex _ (LabelledSimplex.reindex
    (fun i ↦ _) (splitSphere c (0 + 1) 0))
  rw [LabelledSimplex.reindex_comp, reindex_splitSphere]
  refine Equation.gaussSimplex_eq_sphereSimplex _ (fun y s ↦ eqn_hemisphereBowl y s) ?_ _
  have hF : ∀ r (y : Fin ((DualPart.cellIndex 1 1 r).len + 1)),
      ((squareFace.unop r).toOrderHom y : ℕ) =
        (![fun y ↦ 2 * y + 1, fun y ↦ y] : Fin 2 → ℕ → ℕ) r y := by
    intro r y
    fin_cases r <;> fin_cases y <;> rfl
  funext i
  have hmark : ∀ y, hemisphereMark (c + 0) i (((planeIndex c).map squareFace.unop i).toOrderHom y) =
      2 * ((y : ℕ) : ℝ) / (splitCount c (0 + 1) i : ℕ) - 1 := by
    intro y
    have := i.is_lt
    have hy : (y : ℕ) < 2 := by
      have h := lt_of_lt_of_eq y.is_lt
        (congrArg (· + 1) (len_planeIndex c (DualPart.cellIndex 1 1) i))
      change (y : ℕ) < (if (i : ℕ) < c then 1 else if (i : ℕ) = c then 1 else 1) + 1 at h
      simpa only [ite_self] using h
    rw [planeIndex_map_values squareFace.unop _ hF]
    obtain h' | h' : (y : ℕ) = 0 ∨ (y : ℕ) = 1 := by omega
    all_goals
      simp only [hemisphereMark, splitCount, h']
      split_ifs <;> first | omega | norm_num
  refine IntSimplex.ext (funext fun y ↦ funext fun s ↦ ?_) (funext fun y ↦ funext fun s ↦ ?_)
  · refine (blendWindows_one i _ s).1.trans ?_
    refine (congrArg (· - _) (hmark y)).trans ?_
    simp [IntSimplex.reindex, splitIntervals, splitMark, splitSelect]
  · refine (blendWindows_one i _ s).2.trans ?_
    refine (congrArg (· + _) (hmark y)).trans ?_
    simp [IntSimplex.reindex, splitIntervals, splitMark, splitSelect]

/-- **Its triangle is the doubly split middle face.** -/
theorem hemisphereCorner_zero_triangle :
    faceValue (mapSpace.ofHom (hemisphereCorner c 0)) topTriangle
        (cornerBoundary_le topTriangle_mem_cornerBoundary) =
      ((Local.Sub.homOfLE (bandSub_le_south c (0 + 1))).app _).app (op ⦋0⦌)
        (triangleElementZero c) := by
  rw [faceValue_hemisphereCorner_zero]
  refine Subtype.ext ?_
  refine Equation.gaussSimplex_eq_sphereSimplex _ (fun y s ↦ eqn_hemisphereBowl y s) ?_
    ((isTriangleCount_zero c).isPlacedSphere 0)
  have hF : ∀ r (y : Fin ((DualPart.cellIndex 2 0 r).len + 1)),
      ((topTriangle.unop r).toOrderHom y : ℕ) =
        (![fun y ↦ y + 1, fun _ ↦ 1] : Fin 2 → ℕ → ℕ) r y := by
    intro r y
    fin_cases r <;> fin_cases y <;> rfl
  funext i
  have hmark : ∀ y,
      hemisphereMark (c + 0) i (((planeIndex c).map topTriangle.unop i).toOrderHom y) =
      centredMark ((planeIndex c).obj (DualPart.cellIndex 2 0) i).len y := by
    intro y
    have := i.is_lt
    have hlen := len_planeIndex c (DualPart.cellIndex 2 0) i
    change _ = if (i : ℕ) < c then 1 else if (i : ℕ) = c then 2 else 0 at hlen
    have hy : (y : ℕ) < (if (i : ℕ) < c then 1 else if (i : ℕ) = c then 2 else 0) + 1 :=
      y.is_lt.trans_eq (congrArg (· + 1) hlen)
    simp only [centredMark, hemisphereMark, planeIndex_map_values topTriangle.unop _ hF]
    generalize (y : ℕ) = n at hy ⊢
    rw [hlen]
    obtain h' | h' | h' : n = 0 ∨ n = 1 ∨ n = 2 := by
      split_ifs at hy <;> omega
    all_goals
      split_ifs at hy ⊢ <;> first | omega | norm_num [h']
  refine IntSimplex.ext (funext fun y ↦ funext fun s ↦ ?_) (funext fun y ↦ funext fun s ↦ ?_)
  · exact (blendWindows_one i _ s).1.trans (congrArg (· - _) (hmark y))
  · exact (blendWindows_one i _ s).2.trans (congrArg (· + _) (hmark y))

variable {X : Local.Diagram (c + 1 + 0 + 2)} (x : NUpleSimplicialSpace.Obj X)

/-- **Corners of theories on the lower half of the circle are universal caps.** -/
theorem mk_mem_capClasses_lowerCornerZero (hX : IsTangleTarget (c + 1) X)
    (hf : Canon.IsInjectivelyFibrant X)
    (d : basedHalf c 0 X x _ (bandSub_le_south c (0 + 1)) ⟶
      mapSpace (shape pairCorner).toDiagram (bottomPlane (basedSolid c X x)))
    (hd : d ≫ mapSpace.precomp (shapeMap cornerBoundary_le) _ = restrictToBand c 0 X x _ _ ≫
      boundaryReading (bandTriangleZero c X x) (bandTriangleZero_base c X x))
    (hd' : d ≫ faceEval squareFace squareFace_mem = lowerValue c 0 X x ≫
      (eqToHom (congrArg Sigma.fst (basedPlane_pointed_succ c X x))).app _ ≫
        lowerSquare _ (basedSolidPoint c X x))
    (hb : IsPlane (bottomPlane (basedSolid c X x))) (z) :
    SSet.π₀.mk (d.app (op ⦋0⦌) z) ∈ capClasses hb := by
  let X' := (NUpleSimplicialSpace.truncation (c + 2) 1).obj X
  have hf' : Canon.IsInjectivelyFibrant X' :=
    hf.of_adjunction ((appendInitAdjunction (c + 2)).whiskerLeft SSet.{0})
  have hX' : IsTangleTarget (c + 1) X' := IsTangleTarget.truncation (k := c + 1) (m := c + 2) hX
  have hA := isAdjointable_plane_of_isTangleTarget (j := c) hX' le_rfl
  let R := strictTranspose (emptyBand c (0 + 1) ≫ Local.Sub.homOfLE
    (bandSub_le_south c (0 + 1))) X x ≫ pullback.fst _ _
  obtain ⟨φ, hφ⟩ := mapSpace.ofHom_surjective (R.app (op ⦋0⦌) z)
  have e : (mapSpace.postcomp _ (bottomRead c X x)).app (op ⦋0⦌) (d.app (op ⦋0⦌) z) =
      mapSpace.ofHom (hemisphereCorner c 0 ≫ Functor.whiskerLeft (planeIndex c).op φ) := by
    refine Types.ext_of_isPullback ((isPullback_capBox_capTop _).map
      ((evaluation _ _).obj (op ⦋0⦌))) ?_ ?_
    · refine Eq.trans ?_ (Eq.symm ((faceEval_app_zero _ _ _).trans
        (show _ = _ from congrArg ((φ.app _).app (op ⦋0⦌))
          (hemisphereCorner_zero_square (c := c)))))
      exact app_eq_of_valueAt (f := R)
        ((lowerCornerZero_read hd hd').1.trans (Category.assoc _ _ _).symm) z hφ
    · refine Eq.trans ?_ (Eq.symm ((faceEval_app_zero _ _ _).trans
        (show _ = _ from congrArg ((φ.app _).app (op ⦋0⦌))
          (hemisphereCorner_zero_triangle (c := c)))))
      exact app_eq_of_valueAt (f := R)
        ((lowerCornerZero_read hd hd').2.trans (Category.assoc _ _ _).symm) z hφ
  refine mk_mem_capClasses_of_iso_of_births (j := c) (x := truncationBase X x) hf'
    hX'.isNFoldSegal (hX'.satisfiesCSS _ le_rfl) hA (isBirth_halfBirth (c := c) (m := 0))
    isMirroredBirth_halfMirror π₀_mk_corner_halfBirths φ hb
    (bottomPlaneBasedSolidIso c X x) _ ?_ ?_
  · refine precomp_outerBase_postcomp _ (bottomPlaneBasedSolidIso_point c X x) _ ?_
    have h : d ≫ mapSpace.precomp
        (shapeMap (outerBase_le_left.trans cornerLeft_le_pairCorner)) _ =
        SSet.const (constVertex (shape outerBase).toDiagram
          (bottomPoint _ (basedSolidPoint c X x))) := by
      rw [show shapeMap (outerBase_le_left.trans cornerLeft_le_pairCorner) =
        shapeMap outerBase_le_boundary ≫ shapeMap cornerBoundary_le from rfl, mapSpace.precomp_comp,
        reassoc_of% hd, show boundaryReading (bandTriangleZero c X x)
          (bandTriangleZero_base c X x) ≫ mapSpace.precomp (shapeMap outerBase_le_boundary) _ =
            SSet.const (constVertex _ _) from faceLift_base _ _ _ _ _, SSet.comp_const]
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app h _) z).trans (const_app_vertex _ _)
  · refine (congrArg SSet.π₀.mk e).trans ?_
    have hk := π₀_mk_hemisphereCorner (c := c) (m := 0)
    simp only [regionCorner, oldData, toCorner, mapSpace.precomp_ofHom, ← Category.assoc] at hk ⊢
    exact mapSpace.π₀_mk_ofHom_comp_right hk _

end TangleGeneral.Values

end
