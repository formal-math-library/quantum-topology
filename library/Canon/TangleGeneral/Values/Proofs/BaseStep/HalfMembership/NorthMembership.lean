import Canon.TangleGeneral.Values.Proofs.BaseStep.HalfCorner
import Canon.TangleGeneral.Values.Proofs.BaseStep.HalfMembership.Reflect
import Canon.TangleGeneral.Values.Proofs.Hemispheres.SphereReverse

/-!
# Corners of theories on the upper half

The reflection of the last coordinate makes a theory on the half above one on the half below, in
the truncation read backwards in its last direction.  A corner of the bottom plane read backwards,
over the band and with the square of the upper half, has there the values of this theory at the
lower half and at the doubly split middle face.  So it is a universal cap.

## Main results

* `TangleGeneral.Values.bottomPlaneReverseIso_incl`: both readings of the reversed bottom plane.
* `TangleGeneral.Values.halfReflect_southSquare`: the lower square goes to the upper one.
* `TangleGeneral.Values.exists_π₀_mk_upperCorner`: **the corner of an upper half.**
* `TangleGeneral.Values.mk_mem_capClasses_upperCorner`: **the membership.**
-/

open CategoryTheory Simplicial Opposite Limits HigherCat HigherBord HigherTangle
open TangleGeneral.Local TangleGeneral.Labels TangleGeneral.Slices
open CobordismLow.DimensionTwo (DualPart.cellIndex)
open CobordismLow.Local (pairIndex pairCorner cornerBoundary cornerBoundary_le)
open CobordismGeneral.Values (revDirections)
open Canon (mapSpace)

noncomputable section

namespace TangleGeneral.Values

/-- The based plane in the plane gives the values of the target. -/
theorem basedPlaneIncl_app (j : ℕ) (X : Local.Diagram (j + 2)) (x : NUpleSimplicialSpace.Obj X)
    (K : (Fin 2 → SimplexCategory)ᵒᵖ) :
    (basedPlaneIncl j X x).app K = planeVal j X x K := by
  induction j with
  | zero => rfl
  | succ j ih => exact congrArg (· ≫ _) (ih (loopFibre X x) (loopPoint X x))

/-- **The reversed bottom plane, in the truncation read backwards, is read as the bottom plane.** -/
theorem bottomPlaneReverseIso_incl (j : ℕ) (X : Local.Diagram (j + 3))
    (x : NUpleSimplicialSpace.Obj X) (K : (Fin 2 → SimplexCategory)ᵒᵖ) :
    (bottomPlaneReverseIso j X x).hom.app K ≫
        (basedPlaneIncl j (reversedTruncation X) (truncationBase X x)).app K =
      (bottomRead j X x).app K := by
  refine (congrArg (_ ≫ ·) (basedPlaneIncl_app j _ _ K)).trans ?_
  refine (Category.assoc _ _ _).trans ?_
  exact congrArg ((bottomPlaneBasedSolidIso j X x).hom.app K ≫ ·)
    ((reverseBasedPlaneIso_planeVal j _ _ K).trans (basedPlaneIncl_app j _ _ K).symm)

/-- A map out of the half above gives one out of the half below into the target read backwards
in its last direction. -/
theorem exists_reflectedMap {c n : ℕ} (i : Fin (c + 1 + n)) (hi : i = lastAxis c n)
    {T : Local.Diagram (c + 1 + n)}
    (θ : (halfSub c n (northPole n)).toDiagram ⟶ T) :
    ∃ φ : (halfSub c n (southPole n)).toDiagram ⟶ Values.reverse i T,
      ∀ K, φ.app K = (halfReflect c n).app K ≫ θ.app K := by
  subst hi
  exact ⟨halfReflect c n ≫ Functor.whiskerLeft _ θ, fun _ ↦ rfl⟩

variable (c m : ℕ)

/-- **The lower square goes to the upper one.** -/
theorem halfReflect_southSquare :
    ((halfReflect c (m + 1 + 1)).app _).app (op ⦋0⦌) (southSquare c m) = northSquare c m := by
  let B := (halfSub c (m + 1 + 1) (northPole (m + 1 + 1))).toDiagram
  let g := eqToHom (forgetTime_planeIndex_edge c m)
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app ((halfReflect c (m + 1 + 1)).naturality g)
    (op ⦋0⦌)) (lowerElement c (m + 1))).trans ?_
  refine (congrArg ((B.map ((revDirections (lastAxis c (m + 1 + 1))).op.map g)).app (op ⦋0⦌))
    (halfReflect_lowerElement c (m + 1))).trans ?_
  exact ConcreteCategory.congr_hom (NatTrans.congr_app
    (@map_indexIso _ B _ _ ((revDirections (lastAxis c (m + 1 + 1))).op.map g) g
      (Functor.map_isIso _ _) (eqToIso (forgetTime_planeIndex_edge c m)).isIso_hom) (op ⦋0⦌)) _

/-- **The triangle goes to the triangle.** -/
theorem halfReflect_triangleElement :
    ((halfReflect c (m + 1 + 1)).app _).app (op ⦋0⦌)
        (((Sub.homOfLE (bandSub_le_south c (m + 1 + 1))).app _).app (op ⦋0⦌)
          (triangleElement c m)) =
      ((Sub.homOfLE (bandSub_le_north c (m + 1 + 1))).app _).app (op ⦋0⦌) (triangleElement c m) :=
  congrArg (((Sub.homOfLE (bandSub_le_north c (m + 1 + 1))).app _).app (op ⦋0⦌))
    (bandReflect_triangleElement c m)

section North

variable {c m} {X : Local.Diagram (c + 1 + (m + 1) + 2)} {x : NUpleSimplicialSpace.Obj X}
  {d : basedHalf c (m + 1) X x _ (bandSub_le_north c (m + 1 + 1)) ⟶
    mapSpace (shape pairCorner).toDiagram
      (Values.reverse 1 (bottomPlane (basedSolid (c + 1 + m) X x)))}

/-- Its bottom and outer sides are the base. -/
theorem upperCorner_outerBase (h₁ : d ≫ mapSpace.precomp (shapeMap cornerBoundary_le) _ =
      restrictToBand c (m + 1) X x _ (bandSub_le_north c (m + 1 + 1)) ≫
        boundaryReading (Y := Values.reverse 1 (bottomPlane (basedSolid (c + 1 + m) X x)))
          (bandTriangle c m X x) (reverse_outer_vertices (bandTriangle_base c m X x))) :
    d ≫ mapSpace.precomp (shapeMap (outerBase_le_left.trans cornerLeft_le_pairCorner)) _ =
      SSet.const (constVertex (shape outerBase).toDiagram
        (reversePoint _ (basedSolidPoint (c + 1 + m) X x))) := by
  rw [show shapeMap (outerBase_le_left.trans cornerLeft_le_pairCorner) =
    shapeMap outerBase_le_boundary ≫ shapeMap cornerBoundary_le from rfl, mapSpace.precomp_comp,
    reassoc_of% h₁, show boundaryReading (Y := Values.reverse 1 (bottomPlane _))
      (bandTriangle c m X x) (reverse_outer_vertices (bandTriangle_base c m X x)) ≫
      mapSpace.precomp (shapeMap outerBase_le_boundary) _ = SSet.const (constVertex _ _) from
        faceLift_base _ _ _ _ _, SSet.comp_const]

/-- The triangle of the corner is that of the band. -/
theorem upperCorner_topTriangle (h₁ : d ≫ mapSpace.precomp (shapeMap cornerBoundary_le) _ =
      restrictToBand c (m + 1) X x _ (bandSub_le_north c (m + 1 + 1)) ≫
        boundaryReading (Y := Values.reverse 1 (bottomPlane (basedSolid (c + 1 + m) X x)))
          (bandTriangle c m X x) (reverse_outer_vertices (bandTriangle_base c m X x))) :
    d ≫ faceEval topTriangle (cornerBoundary_le topTriangle_mem_cornerBoundary) =
      restrictToBand c (m + 1) X x _ (bandSub_le_north c (m + 1 + 1)) ≫ bandTriangle c m X x := by
  rw [← precomp_shapeMap_faceEval cornerBoundary_le topTriangle topTriangle_mem_cornerBoundary]
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₁).trans
    ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (boundaryReading_faceEval _))))

/-- The face of the corner read in the truncation read backwards is that read in the truncation. -/
theorem postcomp_reverse_faceEval {J : (Fin 2 → SimplexCategory)ᵒᵖ} {f : op pairIndex ⟶ J}
    (h : labelledFace f ∈ pairCorner) :
    d ≫ mapSpace.postcomp _ ((bottomPlaneReverseIso (c + 1 + m) X x).hom ≫
        basedPlaneIncl (c + 1 + m) (reversedTruncation X) (truncationBase X x)) ≫ faceEval f h =
      (d ≫ faceEval f h) ≫ (bottomRead (c + 1 + m) X x).app J := by
  refine (congrArg (d ≫ ·) ((postcomp_faceEval _ f h).trans (congrArg (faceEval f h ≫ ·) ?_))).trans
    (Category.assoc _ _ _).symm
  exact (NatTrans.comp_app _ _ _).trans (bottomPlaneReverseIso_incl (c + 1 + m) X x J)

/-- **A reversed corner over the band with the square of an upper half**, read in the truncation
read backwards, is up to a path the image of the corner of a birth under the reflected theory. -/
theorem exists_π₀_mk_upperCorner
    (h₁ : d ≫ mapSpace.precomp (shapeMap cornerBoundary_le) _ =
      restrictToBand c (m + 1) X x _ (bandSub_le_north c (m + 1 + 1)) ≫
        boundaryReading (Y := Values.reverse 1 (bottomPlane (basedSolid (c + 1 + m) X x)))
          (bandTriangle c m X x) (reverse_outer_vertices (bandTriangle_base c m X x)))
    (h₂ : d ≫ faceEval squareFace squareFace_mem = upperValue c (m + 1) X x ≫
      (eqToHom (congrArg Sigma.fst (basedPlane_pointed_succ (c + 1 + m) X x))).app _ ≫
        loopSquare _ (basedSolidPoint (c + 1 + m) X x)) (z) :
    ∃ φ : (halfSub c (m + 1 + 1) (southPole (m + 1 + 1))).toDiagram ⟶ reversedTruncation X,
      SSet.π₀.mk ((mapSpace.postcomp _ ((bottomPlaneReverseIso (c + 1 + m) X x).hom ≫
          basedPlaneIncl (c + 1 + m) (reversedTruncation X) (truncationBase X x))).app (op ⦋0⦌)
            (d.app (op ⦋0⦌) z)) =
      SSet.π₀.mk (regionCorner (mapSpace.ofHom
        (halfBirth c (m + 1) ≫ Functor.whiskerLeft (planeIndex (c + 1 + m)).op φ))) := by
  let R := strictTranspose (emptyBand c (m + 1 + 1) ≫ Local.Sub.homOfLE
    (bandSub_le_north c (m + 1 + 1))) X x ≫ pullback.fst _ _
  obtain ⟨θ, hθ⟩ := mapSpace.ofHom_surjective (R.app (op ⦋0⦌) z)
  obtain ⟨φ, hφ⟩ := exists_reflectedMap (c := c) (n := m + 1 + 1) (Fin.last (c + 1 + m + 1))
    (Fin.ext (by simp [sphereAxis]; omega)) θ
  have hφ' : ∀ {J : (Fin (c + 1 + m + 2) → SimplexCategory)ᵒᵖ} {y u} (_ :
      ((halfReflect c (m + 1 + 1)).app J).app (op ⦋0⦌) y = u),
      (φ.app J).app (op ⦋0⦌) y = (θ.app _).app (op ⦋0⦌) u := fun {J y u} e ↦
    (ConcreteCategory.congr_hom (NatTrans.congr_app (hφ J) (op ⦋0⦌)) y).trans
      (congrArg ((θ.app _).app (op ⦋0⦌)) e)
  refine ⟨φ, π₀_mk_eq_regionCorner_halfBirth φ _ ?_ ?_⟩
  · rw [← southSquare_eq_halfSquare]
    refine (faceEval_app_zero _ squareFace_mem _).symm.trans ?_
    refine (ConcreteCategory.congr_hom
      (NatTrans.congr_app (postcomp_reverse_faceEval squareFace_mem) _) z).trans ?_
    refine Eq.trans ?_ (hφ' (halfReflect_southSquare c m)).symm
    refine app_eq_of_valueAt (f := R) (Eq.trans ?_ (Category.assoc _ _ _).symm) z hθ
    refine Eq.trans ?_ (upperSquare_read c m X x)
    exact (congrArg (· ≫ _) (h₂.trans (Category.assoc _ _ _).symm)).trans (Category.assoc _ _ _)
  · rw [halfTriangle_eq]
    refine (faceEval_app_zero _
      (cornerBoundary_le topTriangle_mem_cornerBoundary) _).symm.trans ?_
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app
      (postcomp_reverse_faceEval (d := d) (f := topTriangle)
        (cornerBoundary_le topTriangle_mem_cornerBoundary)) _) z).trans ?_
    refine Eq.trans ?_ (hφ' (halfReflect_triangleElement c m)).symm
    refine app_eq_of_valueAt (f := R) (Eq.trans ?_ (Category.assoc _ _ _).symm) z hθ
    refine Eq.trans ?_ (restrictToBand_north_bandTriangle_read c m X x)
    exact (congrArg (· ≫ _) (upperCorner_topTriangle h₁)).trans (Category.assoc _ _ _)

/-- **Corners of theories on the upper half are universal caps.** -/
theorem mk_mem_capClasses_upperCorner (hX : IsTangleTarget (c + 1) X)
    (hf : Canon.IsInjectivelyFibrant X)
    (ρ : basedHalf c (m + 1) X x _ (bandSub_le_north c (m + 1 + 1)) ⟶
      pullback (boundaryReading
        (Y := Values.reverse 1 (bottomPlane (basedSolid (c + 1 + m) X x)))
        (bandTriangle c m X x) (reverse_outer_vertices (bandTriangle_base c m X x)))
        (reverseBoundaryMap (basedSolid (c + 1 + m) X x)))
    (hρ : ρ ≫ pullback.fst _ _ = restrictToBand c (m + 1) X x _ _)
    (hρ' : ρ ≫ pullback.snd _ _ ≫ faceEval squareFace squareFace_mem = upperValue c (m + 1) X x ≫
      (eqToHom (congrArg Sigma.fst (basedPlane_pointed_succ (c + 1 + m) X x))).app _ ≫
        loopSquare _ (basedSolidPoint (c + 1 + m) X x))
    (hb : IsPlane (Values.reverse 1 (bottomPlane (basedSolid (c + 1 + m) X x)))) (z) :
    SSet.π₀.mk ((ρ ≫ pullback.snd _ _).app (op ⦋0⦌) z) ∈ capClasses hb := by
  have h₁ : (ρ ≫ pullback.snd _ _) ≫ mapSpace.precomp (shapeMap cornerBoundary_le) _ =
      restrictToBand c (m + 1) X x _ (bandSub_le_north c (m + 1 + 1)) ≫
        boundaryReading (Y := Values.reverse 1 (bottomPlane (basedSolid (c + 1 + m) X x)))
          (bandTriangle c m X x) (reverse_outer_vertices (bandTriangle_base c m X x)) := by
    rw [Category.assoc, ← pullback.condition, reassoc_of% hρ]
  obtain ⟨hX', hf'⟩ := isTangleTarget_reversedTruncation (j := c + 1 + m) hX hf
  have hj : c + 1 ≤ c + 1 + m + 1 := by omega
  have hA := isAdjointable_plane_of_isTangleTarget (j := c + 1 + m) hX' hj
  obtain ⟨φ, e⟩ := exists_π₀_mk_upperCorner h₁ ((Category.assoc _ _ _).trans hρ') z
  refine mk_mem_capClasses_of_iso_of_births (j := c + 1 + m)
    (X := reversedTruncation (j := c + 1 + m) X)
    (x := truncationBase X x) hf'
    hX'.isNFoldSegal (hX'.satisfiesCSS _ hj) hA (isBirth_halfBirth (c := c) (m := m + 1))
    isMirroredBirth_halfMirror π₀_mk_corner_halfBirths φ hb
    (bottomPlaneReverseIso (c + 1 + m) X x) _ ?_ e
  refine precomp_outerBase_postcomp _ (bottomPlaneReverseIso_point (c + 1 + m) X x) _ ?_
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app (upperCorner_outerBase h₁) _) z).trans
    (const_app_vertex _ _)

end North

end TangleGeneral.Values

end
