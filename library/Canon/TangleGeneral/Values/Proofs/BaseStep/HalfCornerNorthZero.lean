import Canon.TangleGeneral.Values.Proofs.BaseStep.HalfCornerZero
import Canon.TangleGeneral.Values.Proofs.BaseStep.HalfMembership.NorthMembership

/-!
# Corners of theories on the upper half of the circle

Reflected in the last coordinate, the lower half of the split circle is the upper one and the
doubly split middle face is itself.  So a corner of the bottom plane read backwards, over the
triangle of the band with the value at the upper half as square, is in the truncation read
backwards the image of the corner of the lower hemisphere, and so a universal cap.

## Main results

* `TangleGeneral.Values.halfReflect_southSquareZero`, `bandReflect_triangleElementZero`
* `TangleGeneral.Values.mk_mem_capClasses_upperCornerZero`: **the membership in dimension zero.**
-/

open CategoryTheory Simplicial Opposite Limits HigherCat HigherBord HigherTangle
open TangleGeneral.Labels TangleGeneral.Slices
open CobordismLow.Local (pairIndex pairCorner cornerBoundary cornerBoundary_le)
open CobordismLow.DimensionTwo (DualPart.cellIndex)
open CobordismGeneral.Values (revDirections)
open Canon (mapSpace)

noncomputable section

namespace TangleGeneral.Values

variable (c : ℕ)

/-- **The lower half of the circle, reflected, is the upper one**, as squares. -/
theorem halfReflect_southSquareZero :
    ((halfReflect c (0 + 1)).app (op ((planeIndex c).obj (DualPart.cellIndex 1 1)))).app (op ⦋0⦌)
        (southSquareZero c) = northSquareZero c := by
  let e := eqToHom (forgetTime_planeIndex_edgeZero c)
  refine ((ConcreteCategory.congr_hom (NatTrans.congr_app
    ((halfReflect c (0 + 1)).naturality e) (op ⦋0⦌)) (lowerElement c 0)).trans ?_)
  refine (NatTrans.comp_app_apply _ _ _ _).trans ((congrArg
    (((Values.reverse _ (halfSub c (0 + 1) (northPole (0 + 1))).toDiagram).map e).app (op ⦋0⦌))
      (halfReflect_lowerElement (c := c) (m := 0))).trans ?_)
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (congrArg
    (halfSub c (0 + 1) (northPole (0 + 1))).toDiagram.map
      (eqToHom_map (revDirections (lastAxis c (0 + 1))).op
        (forgetTime_planeIndex_edgeZero c))) (op ⦋0⦌)) (upperElement c 0)

/-- **The triangle of the band of the circle is kept.** -/
theorem bandReflect_triangleElementZero :
    ((bandReflect c (0 + 1)).app (op ((planeIndex c).obj
      (DualPart.cellIndex 2 0)))).app (op ⦋0⦌) (triangleElementZero c) = triangleElementZero c := by
  refine Subtype.ext ((reflect_sphereSimplex _).trans ?_)
  change _ = sphereSimplex (centredIntervals (fun i : Fin (c + 1 + (0 + 1)) ↦
    ((planeIndex c).obj (DualPart.cellIndex 2 0) i).len) 0) _
  congr 1
  funext i
  unfold reflectWindows
  split_ifs with h
  · have hk : ((planeIndex c).obj (DualPart.cellIndex 2 0) i).len = 0 := by
      refine (isTriangleCount_zero c i).trans ?_
      rw [h]
      simp [lastAxis, sphereAxis]
    refine IntSimplex.ext (funext fun t ↦ funext fun s ↦ ?_) (funext fun t ↦ funext fun s ↦ ?_)
    all_goals
      have ht : (t.rev : ℕ) < 0 + 1 := lt_of_lt_of_eq t.rev.is_lt (congrArg (· + 1) hk)
      have ht' : (t : ℕ) < 0 + 1 := lt_of_lt_of_eq t.is_lt (congrArg (· + 1) hk)
      simp only [negIntervals, centredIntervals, centredMark, hk]
      rw [show ((t.rev : ℕ) : ℝ) = 0 by exact_mod_cast (show (t.rev : ℕ) = 0 by omega),
        show ((t : ℕ) : ℝ) = 0 by exact_mod_cast (show (t : ℕ) = 0 by omega)]
      norm_num
  · rfl

variable {c} {X : Local.Diagram (c + 1 + 0 + 2)} (x : NUpleSimplicialSpace.Obj X)

/-- **Corners of theories on the upper half of the circle are universal caps.** -/
theorem mk_mem_capClasses_upperCornerZero (hX : IsTangleTarget (c + 1) X)
    (hf : Canon.IsInjectivelyFibrant X)
    (ρ : basedHalf c 0 X x _ (bandSub_le_north c (0 + 1)) ⟶
      pullback (boundaryReading (Y := Values.reverse 1 (bottomPlane (basedSolid c X x)))
        (bandTriangleZero c X x) (reverse_outer_vertices (bandTriangleZero_base c X x)))
        (reverseBoundaryMap (basedSolid c X x)))
    (hρ : ρ ≫ pullback.fst _ _ = restrictToBand c 0 X x _ _)
    (hρ' : ρ ≫ pullback.snd _ _ ≫ faceEval squareFace squareFace_mem = upperValue c 0 X x ≫
      (eqToHom (congrArg Sigma.fst (basedPlane_pointed_succ c X x))).app _ ≫
        loopSquare _ (basedSolidPoint c X x))
    (hb : IsPlane (Values.reverse 1 (bottomPlane (basedSolid c X x)))) (z) :
    SSet.π₀.mk ((ρ ≫ pullback.snd _ _).app (op ⦋0⦌) z) ∈ capClasses hb := by
  obtain ⟨hX', hf'⟩ := isTangleTarget_reversedTruncation (j := c) hX hf
  have hA := isAdjointable_plane_of_isTangleTarget (j := c) hX' le_rfl
  let d := ρ ≫ pullback.snd _ _
  have hd : d ≫ reverseBoundaryMap (basedSolid c X x) = restrictToBand c 0 X x _ _ ≫
      boundaryReading (Y := Values.reverse 1 (bottomPlane (basedSolid c X x)))
        (bandTriangleZero c X x) (reverse_outer_vertices (bandTriangleZero_base c X x)) :=
    (Category.assoc _ _ _).trans ((congrArg (ρ ≫ ·) pullback.condition.symm).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hρ)))
  let R := strictTranspose (emptyBand c (0 + 1) ≫ Local.Sub.homOfLE
    (bandSub_le_north c (0 + 1))) X x ≫ pullback.fst _ _
  obtain ⟨φ, hφ⟩ := mapSpace.ofHom_surjective (R.app (op ⦋0⦌) z)
  let ψ : (halfSub c (0 + 1) (southPole (0 + 1))).toDiagram ⟶ reversedTruncation X :=
    halfReflect c (0 + 1) ≫ Functor.whiskerLeft _ φ
  let i := bottomPlaneReverseIso c X x
  let g := i.hom ≫ basedPlaneIncl c (reversedTruncation X) (truncationBase X x)
  have e : (mapSpace.postcomp _ g).app (op ⦋0⦌) (d.app (op ⦋0⦌) z) =
      mapSpace.ofHom (hemisphereCorner c 0 ≫ Functor.whiskerLeft (planeIndex c).op ψ) := by
    have key : ∀ {J : (Fin 2 → SimplexCategory)ᵒᵖ} (f : op pairIndex ⟶ J)
        (h : labelledFace f ∈ pairCorner),
        (faceEval f h).app (op ⦋0⦌) ((mapSpace.postcomp _ g).app (op ⦋0⦌) (d.app (op ⦋0⦌) z)) =
        ((d ≫ faceEval f h) ≫
          (bottomRead c X x).app J).app (op ⦋0⦌) z := by
      intro J f h
      rw [← bottomPlaneReverseIso_incl]
      exact ConcreteCategory.congr_hom
        (NatTrans.congr_app (postcomp_faceEval g f h) (op ⦋0⦌)) _
    refine Types.ext_of_isPullback ((isPullback_capBox_capTop _).map
      ((evaluation _ _).obj (op ⦋0⦌))) ?_ ?_
    · refine Eq.trans ((key squareFace squareFace_mem).trans ?_) (Eq.symm
        ((faceEval_app_zero _ _ _).trans (show _ = _ from
          (congrArg ((ψ.app _).app (op ⦋0⦌)) (hemisphereCorner_zero_square (c := c))).trans
            (congrArg ((φ.app _).app (op ⦋0⦌)) (halfReflect_southSquareZero c)))))
      refine app_eq_of_valueAt (f := R) ?_ z hφ
      refine (congrArg (· ≫ _) ((Category.assoc _ _ _).trans hρ')).trans ?_
      refine (Category.assoc _ _ _).trans ?_
      exact (Category.assoc _ _ _).trans ((Category.assoc _ _ _).symm.trans
        ((upperSquareZero_read c X x).trans (Category.assoc _ _ _).symm))
    · refine Eq.trans ((key topTriangle
        (cornerBoundary_le topTriangle_mem_cornerBoundary)).trans ?_) (Eq.symm
        ((faceEval_app_zero _ _ _).trans (show _ = _ from
          (congrArg ((ψ.app _).app (op ⦋0⦌)) (hemisphereCorner_zero_triangle (c := c))).trans
            (congrArg (fun t ↦ (φ.app _).app (op ⦋0⦌)
              (((Local.Sub.homOfLE (bandSub_le_north c (0 + 1))).app _).app (op ⦋0⦌) t))
              (bandReflect_triangleElementZero c)))))
      refine app_eq_of_valueAt (f := R) ?_ z hφ
      refine (congrArg (· ≫ _) ?_).trans ((Category.assoc _ _ _).trans
        ((restrictToBand_north_bandTriangleZero_read c X x).trans (Category.assoc _ _ _).symm))
      rw [← precomp_shapeMap_faceEval cornerBoundary_le topTriangle topTriangle_mem_cornerBoundary]
      exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hd).trans
        ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (boundaryReading_faceEval _))))
  refine mk_mem_capClasses_of_iso_of_births (j := c) (X := reversedTruncation X)
    (x := truncationBase X x) hf'
    hX'.isNFoldSegal (hX'.satisfiesCSS _ le_rfl) hA (isBirth_halfBirth (c := c) (m := 0))
    isMirroredBirth_halfMirror π₀_mk_corner_halfBirths ψ hb i _ ?_ ?_
  · refine precomp_outerBase_postcomp _ (bottomPlaneReverseIso_point c X x) _ ?_
    have h : d ≫ mapSpace.precomp
        (shapeMap (outerBase_le_left.trans cornerLeft_le_pairCorner)) _ =
        SSet.const (constVertex (shape outerBase).toDiagram
          (reversePoint _ (basedSolidPoint c X x))) := by
      rw [show shapeMap (outerBase_le_left.trans cornerLeft_le_pairCorner) =
        shapeMap outerBase_le_boundary ≫ shapeMap cornerBoundary_le from rfl, mapSpace.precomp_comp,
        reassoc_of% hd, show boundaryReading
          (Y := Values.reverse 1 (bottomPlane (basedSolid c X x)))
          (bandTriangleZero c X x) (reverse_outer_vertices (bandTriangleZero_base c X x)) ≫
            mapSpace.precomp (shapeMap outerBase_le_boundary) _ = SSet.const (constVertex _ _) from
              faceLift_base _ _ _ _ _, SSet.comp_const]
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app h _) z).trans (const_app_vertex _ _)
  · refine (congrArg SSet.π₀.mk e).trans ?_
    have hk := π₀_mk_hemisphereCorner (c := c) (m := 0)
    simp only [regionCorner, oldData, toCorner, mapSpace.precomp_ofHom, ← Category.assoc] at hk ⊢
    exact mapSpace.π₀_mk_ofHom_comp_right hk _

end TangleGeneral.Values

end
