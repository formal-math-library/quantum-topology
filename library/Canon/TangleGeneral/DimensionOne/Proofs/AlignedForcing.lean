import Canon.TangleGeneral.DimensionOne.Proofs.BaseValues.AlignedMirrorOldValues
import Canon.TangleGeneral.DimensionOne.Proofs.BaseValues.AlignedOldValues
import Canon.TangleGeneral.DimensionOne.Proofs.BaseValues.CornerMotion
import Canon.TangleGeneral.DimensionOne.Proofs.Halves.ConfigurationReading
import Canon.TangleGeneral.DimensionOne.Proofs.Halves.FacesReading
import Canon.TangleGeneral.Values.Proofs.Model

/-!
# The forcing data of an aligned turn

At a based square of an aligned turn the capped configuration with the sign of the turn gives old
data, the grid in two colours and the moving minimum, and with the other sign mirrored old data.
The maps out of both configurations are all fillers, read as their long boxes with the values at
the far end, and the corner of both old data is the based square.

## Main results

* `TangleGeneral.DimensionOne.exists_forcingData`: **the forcing data with their corner.**
* `TangleGeneral.DimensionOne.exists_reading_with_forcingData`: a reading of births with them.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HigherCat HigherBord HigherTangle
open CartesianMonoidalCategory (lift)
open TangleGeneral.Local (Sub toPairs)
open TangleGeneral.Generation (forgetSign IsAligned axisStart signedTurnsVal cellIndex_eq_cubeIndex
  isAttached_minimumFamily isAttached_maximumFamily)
open Canon (mapSpace)

noncomputable section

namespace TangleGeneral.DimensionOne

variable {j : ℕ} {C : NUpleSimplicialSpace.{0} (j + 1 + (0 + 1))}
  (hC : IsTangleTarget (j + 1) (C : Local.Diagram (j + 2)))
  {γ : pullback (forgetSign 0 (j + 1))
      (cappedTurn (j + 1) (Canon.InjectiveReplacement.obj C)) ⟶
    mapSpace (lowerFaces (j + 1)).toDiagram (Canon.InjectiveReplacement.obj C)}
  (hγ : γ ≫ mapSpace.precomp (facesShifted (halfLower (j + 1)).ι) _ =
    shapeReading (forgetSign 0 (j + 1)) (Canon.InjectiveReplacement.obj C) (faceEnds (j + 1)))
  (hγa : γ ≫ mapSpace.precomp (lowerFacesBoundary (j + 1)) _ =
    signedEnds (j + 1) (Canon.InjectiveReplacement.obj C))
  (hγm : γ ≫ mapSpace.precomp (lowerMinimum (j + 1)) _ =
    pullback.snd (forgetSign 0 (j + 1)) (cappedTurn (j + 1) (Canon.InjectiveReplacement.obj C)) ≫
      pullback.snd _ _)
  {φ : pullback (signedEnds (j + 1) (Canon.InjectiveReplacement.obj C))
      (mapSpace.precomp (cellEdgeι (j + 1)) (Canon.InjectiveReplacement.obj C)) ⟶
    mapSpace (birthBoundary (j + 1)).toDiagram (Canon.InjectiveReplacement.obj C)}
  (hφ : ∀ {L : SSet.{0}}
    (ψ : L ⟶ pullback (signedEnds (j + 1) (Canon.InjectiveReplacement.obj C))
      (mapSpace.precomp (cellEdgeι (j + 1)) (Canon.InjectiveReplacement.obj C)))
    (θ : L ⟶ mapSpace (halfSource (j + 1) ⋙ tensorRight (Δ[1] : SSet.{0}))
      (Canon.InjectiveReplacement.obj C))
    (q : L ⟶ mapSpace (birthShape (j + 1)).toDiagram (Canon.InjectiveReplacement.obj C)),
    θ ≫ mapSpace.precomp (lowerFaces (j + 1)).ι _ = ψ ≫ pullback.fst _ _ ≫ γ →
    θ ≫ mapSpace.precomp (halfCell (j + 1) false ≫ shiftStart _) _ =
      ψ ≫ pullback.snd _ _ →
    q ≫ mapSpace.precomp
        (Sub.homOfLE ((birthShapeOuter_le (j + 1)).trans (birthShapeSplit_le (j + 1)))) _ =
      ψ ≫ pullback.fst _ _ ≫ outerReading (j + 1) (Canon.InjectiveReplacement.obj C) →
    q ≫ mapSpace.precomp (Sub.lift (halfPiecesMap (j + 1)) (birthShape (j + 1))
        fun w ↦ birthShapeSplit_le (j + 1) _ (mem_birthShapeSplit_halfPieces w)) _ =
      lift (ψ ≫ pullback.fst _ _ ≫
          pullback.fst (forgetSign 0 (j + 1))
            (cappedTurn (j + 1) (Canon.InjectiveReplacement.obj C))) θ ≫
        valueAt (halfConfigurations (j + 1)) →
    Canon.IsHomotopic (ψ ≫ φ) (q ≫ mapSpace.precomp (boundaryToShape (j + 1)) _))

include hC hγ hγa hγm hφ in
/-- **Forcing data at a based square of an aligned turn, with the square as their corner.** -/
theorem exists_forcingData (x : C.Obj) (a : (turns (j + 1)) _⦋0⦌)
    (ha : IsAligned (turnsOf a (ExtSimplex.vertex 0))) (w) :
    ∃ D : ForcingData (cellIndex_eq_cubeIndex j) φ
        (basedLift x a ha w (startSign a)) (basedLift x a ha w !(startSign a)),
      SSet.π₀.mk ((Values.toCorner (Values.plane j _)).app (op ⦋0⦌)
          ((Values.cubeReading j (Values.cubeFaces_pairOld_le j) _).app (op ⦋0⦌) D.old)) =
        SSet.π₀.mk ((toBasedCorner x (alignedBoundary x (startSign a)) ≫ pullback.fst _ _ ≫
          mapSpace.postcomp _ (Values.basedPlaneIncl j _ _)).app (op ⦋0⦌) w) := by
  have hK : ∀ d, SSet.KanComplex (C.obj d) := fun d ↦ hC.kanComplex d.unop
  have hZ := Local.isTarget_replacement hC.isNFoldSegal.1 hK
  have hR := hC.replacement
  have hS := hR.isNFoldSegal
  have hc := hR.satisfiesCSS (Fin.last (j + 1)) le_rfl
  have hY := (Values.plane_replacement hC (le_refl (j + 1))).1
  let v := basedLift x a ha w (startSign a)
  let v' := basedLift x a ha w !(startSign a)
  have hv := isAligned_basedLift x a ha w (startSign a)
  have hv' := isAligned_basedLift x a ha w !(startSign a)
  have hsign : ∀ b, b = (signedTurnsVal ((pullback.fst (forgetSign 0 (j + 1)) _).app _
      (basedLift x a ha w b)) (ExtSimplex.vertex 0)).2 := fun b ↦ by
    rw [turn_basedLift]
    rfl
  have hr : signOf (startSign a) * axisStart (signedTurnsVal
      ((pullback.fst (forgetSign 0 (j + 1)) _).app _ v) (ExtSimplex.vertex 0)).1 = signOf true := by
    rw [axisStart_basedLift]
    cases startSign a <;> simp [signOf]
  have hr' : signOf (!(startSign a)) * axisStart (signedTurnsVal
      ((pullback.fst (forgetSign 0 (j + 1)) _).app _ v') (ExtSimplex.vertex 0)).1 =
        signOf false := by
    rw [axisStart_basedLift]
    cases startSign a <;> simp [signOf]
  obtain ⟨G, hG₁, hG₂, o, ho₁, ho₂⟩ :=
    exists_old_of_motion (startSign a) v (facesShifted_app_vertex hγ v) hZ hv hr
  obtain ⟨G', hG₁', hG₂', o', ho₁', ho₂'⟩ :=
    exists_mirrorOld_of_motion v' (facesShifted_app_vertex hγ v') hZ hv' hr'
  obtain ⟨T, hT, far, hread⟩ := exists_fillers_of_old hZ hS hc hγ hγa hφ v hv (hsign _) hr
    G hG₁ hG₂ o ho₁ ho₂
  obtain ⟨T', hT', far', hread'⟩ := exists_mirrorFillers_of_old hZ hS hc hγ hγa hφ v' hv'
    (hsign _) hr' G' hG₁' hG₂' o' ho₁' ho₂'
  have hcap : ∀ u, (mapSpace.precomp (lowerMinimum (j + 1)) _).app _ (γ.app _ u) =
      (pullback.snd (forgetSign 0 (j + 1)) _ ≫ pullback.snd _ _).app _ u := fun u ↦
    ConcreteCategory.congr_hom (NatTrans.congr_app hγm (op ⦋0⦌)) u
  have hcor := mk_toCorner_eq_of_motion x a ha w (startSign a) (facesShifted_app_vertex hγ v)
    (hcap v) hG₁ hG₂ o ho₁ ho₂
  have hcor' := mk_shiftedCorner_eq_of_motion x a ha w (!(startSign a))
    (facesShifted_app_vertex hγ v') (hcap v') hG₁' hG₂' o' ho₁' ho₂'
  exact ⟨{ old := o
           mirrorOld := o'
           farEnd := 1
           mirrorFarEnd := 1
           farValue := farOuterValue v
           mirrorFarValue := farOuterValue v'
           toFillers := T
           toMirrorFillers := T'
           isWeakEquivalence_toFillers := hT
           isWeakEquivalence_toMirrorFillers := hT'
           far := far
           mirrorFar := far'
           reading := hread
           mirrorReading := hread'
           regular := isRegularOld_of_gridValue _ _ hY _ o ho₁
           mirrorRegular := isRegularMirroredOld_of_gridValue _ _ hY _ o' ho₁'
           farInvertible := isIso_cellValue_farOuterValue v hY
           mirrorFarInvertible := isIso_cellValue_farOuterValue v' hY
           corner := hcor'.trans hcor.symm }, hcor⟩

include hC in
/-- **The boundary of a birth is read so that aligned turns have forcing data.** -/
theorem exists_reading_with_forcingData :
    ∃ φ : pullback (signedEnds (j + 1) (Canon.InjectiveReplacement.obj C))
        (mapSpace.precomp (cellEdgeι (j + 1)) (Canon.InjectiveReplacement.obj C)) ⟶
        mapSpace (birthBoundary (j + 1)).toDiagram (Canon.InjectiveReplacement.obj C),
      Canon.IsHomotopic
        ((mapSpace.tensorEquiv _ (Canon.InjectiveReplacement.obj C) (signedTurns (j + 1)) _).symm
          (Values.configurationFiller (isAttached_maximumFamily (j + 1)).comm _
            (signedFamily_minimaSection (configSection_minimumFamily (j + 1) _)
              (toPairs _ (isAttached_minimumFamily (j + 1)).comm) (pullback.lift_fst _ _ _)) ≫ φ))
        (mapSpace.precomp (birthAttaching (j + 1)) (Canon.InjectiveReplacement.obj C)) ∧
      ∀ (x : C.Obj) (a : (turns (j + 1)) _⦋0⦌) (ha : IsAligned (turnsOf a (ExtSimplex.vertex 0)))
        w, ∃ D : ForcingData (cellIndex_eq_cubeIndex j) φ
            (basedLift x a ha w (startSign a)) (basedLift x a ha w !(startSign a)),
          SSet.π₀.mk ((Values.toCorner (Values.plane j _)).app (op ⦋0⦌)
              ((Values.cubeReading j (Values.cubeFaces_pairOld_le j) _).app (op ⦋0⦌) D.old)) =
            SSet.π₀.mk ((toBasedCorner x (alignedBoundary x (startSign a)) ≫ pullback.fst _ _ ≫
              mapSpace.postcomp _ (Values.basedPlaneIncl j _ _)).app (op ⦋0⦌) w) := by
  obtain ⟨γ, hγ, hγa, hγm, φ, hφ₀, hφ⟩ := exists_reading_of_faceEnds (k := j + 1)
    (Local.isTarget_replacement hC.isNFoldSegal.1 fun d ↦ hC.kanComplex d.unop)
  exact ⟨φ, hφ₀, exists_forcingData hC hγ hγa hγm hφ⟩

end TangleGeneral.DimensionOne
