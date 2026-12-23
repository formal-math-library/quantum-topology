import Canon.TangleGeneral.DimensionOne.Proofs.AlignedPairs
import Canon.TangleGeneral.DimensionOne.Proofs.BaseValues.AlignedTurnValues
import Canon.TangleGeneral.DimensionOne.Proofs.SignedTurns
import Canon.TangleGeneral.Values.Proofs.BirthPath.UnitIff
import Canon.TangleGeneral.Values.Proofs.Pointed.UniversalDetection
import Canon.TangleGeneral.DimensionOne.Proofs.Origin

/-!
# The chosen components at an aligned turn are those of universal caps

Over an aligned turn the two signs read a configuration with a cap as old data and mirrored old
data of one corner.  Both have a pair of fillers exactly when the cap in the corner is universal in
the plane, which is to be universal among based caps.  So the components all of whose signed lifts
extend are those of based universal caps.

## Main results

* `TangleGeneral.DimensionOne.ForcingData.exists_pairs_iff`: **both pairs exactly over universal
  caps.**
* `TangleGeneral.DimensionOne.preimage_componentsOver_eq_universalBasedClasses`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HomotopicalAlgebra HigherCat
open HigherCat.Bridge
open CartesianMonoidalCategory (toUnit)
open SSet.modelCategoryQuillen
open CobordismLow.DimensionTwo.DualPart (IsAdjointable)
open CobordismLow.Local (pairCorner pairOld)
open CobordismGeneral.Generation (cubeIndex cubeFaces_le_cubeWith)
open TangleGeneral.Generation (forgetSign relBoundary cellIndex_eq_cubeIndex)
open TangleGeneral.Values
open Canon (mapSpace IsInjectivelyFibrant)

noncomputable section

namespace TangleGeneral.DimensionOne

/-- A fibre which is contractible has a point over its base. -/
theorem exists_app_eq_of_toUnit {X B : SSet.{0}} (p : X ⟶ B) {b : B _⦋0⦌}
    (h : HigherCat.IsWeakEquivalence (toUnit (pullback p (SSet.const (X := Δ[0]) b)))) :
    ∃ x, p.app (op ⦋0⦌) x = b := by
  obtain ⟨q, -⟩ := h.bijective_mapπ₀.2 (SSet.π₀.mk (SSet.yonedaEquiv (toUnit Δ[0])))
  obtain ⟨w, rfl⟩ := SSet.π₀.mk_surjective q
  refine ⟨(pullback.fst _ (SSet.const (X := Δ[0]) b)).app _ w, ?_⟩
  rw [← NatTrans.comp_app_apply, pullback.condition, NatTrans.comp_app_apply,
    HigherCat.const_app_vertex]

/-- **Both pairs exist exactly over universal caps**: both configurations have pairs of fillers
exactly when the corner of the old data is a universal cap. -/
theorem ForcingData.exists_pairs_iff {j : ℕ} {q : Fin (j + 2) → SimplexCategory}
    {Z : Local.Diagram (j + 2)} {hq : q = cubeIndex (j + 2)} {Q : SSet.{0}}
    {β : Q ⟶ mapSpace (HigherCat.representableBoundary q) Z}
    {φ : pullback β (mapSpace.precomp (HigherCat.representableBoundaryι q) Z) ⟶
      mapSpace (relBoundary q (SSet.boundary 1)).toDiagram Z} {v v' : Q _⦋0⦌}
    (D : ForcingData hq φ v v') (hf : IsInjectivelyFibrant Z) (hS : IsNFoldSegal Z)
    (hc : SatisfiesCSS Z (Fin.last (j + 1)))
    (hadj : ∀ p : levelPoint (NUpleSimplicialSpace.cells 1 (plane j Z)) 1,
      IsAdjointable (NUpleSimplicialSpace.cells 1 (plane j Z)) p) :
    ((∃ z, (pairFillers φ (relBoundary q (SSet.boundary 1)).ι).app (op ⦋0⦌) z = v) ∧
      ∃ z, (pairFillers φ (relBoundary q (SSet.boundary 1)).ι).app (op ⦋0⦌) z = v') ↔
      SSet.π₀.mk ((toCorner (plane j Z)).app (op ⦋0⦌)
          ((cubeReading j (cubeFaces_pairOld_le j) Z).app (op ⦋0⦌) D.old)) ∈
        capClasses (isPlane_plane hf hS hc) := by
  subst hq
  refine ⟨fun h ↦ mk_mem_capClasses_iff.2 (mk_mem_cubeUnitClasses_iff.1
    (mk_mem_unitClasses_of_pairs hf hS hc v' D.isWeakEquivalence_toMirrorFillers D.mirrorFarEnd
      D.mirrorFar D.mirrorReading h.2 v D.isWeakEquivalence_toFillers D.farEnd D.far D.reading h.1
      hadj (isZigzag_of_isRegularOld hf hS hc D.regular D.farInvertible)
      (isMirroredZigzag_of_isRegularMirroredOld hf hS hc D.mirrorRegular D.mirrorFarInvertible)
      D.corner).1).corner, fun h ↦ ?_⟩
  rw [mk_mem_capClasses_iff] at h
  have ho : SSet.π₀.mk D.old ∈ cubeUnitClasses (isPlane_plane hf hS hc) :=
    mk_mem_cubeUnitClasses_iff.2 (.of_corner D.regular.left D.regular.right h)
  have ho' : SSet.π₀.mk D.mirrorOld ∈ cubeMirrorClasses (isPlane_plane hf hS hc) := by
    rw [cubeMirrorClasses, Set.mem_preimage, SSet.mapπ₀_mk]
    exact D.mirrorRegular.mem_mirrorUnitClasses (h.of_π₀_eq D.corner.symm)
  exact ⟨exists_app_eq_of_toUnit _ (isWeakEquivalence_toUnit_pairs_fibre_of_edge hf hS hc v ho
      D.isWeakEquivalence_toFillers D.farEnd D.far D.reading),
    exists_app_eq_of_toUnit _ (isWeakEquivalence_toUnit_pairs_fibre_of_mirroredEdge hf hS hc v'
      ho' D.isWeakEquivalence_toMirrorFillers D.mirrorFarEnd D.mirrorFar D.mirrorReading)⟩

variable {j : ℕ} {C : NUpleSimplicialSpace.{0} (j + 1 + (0 + 1))}
  (hC : IsTangleTarget (j + 1) (C : Local.Diagram (j + 2))) (x : C.Obj)
  (e : pointedConfigurations (timedEmpty (basePlanes (j + 1) Bool)) x ⟶
    boundaryData (C := (C : Local.Diagram (j + 2))) x)
  (a : (turns (j + 1)) _⦋0⦌)
  (hβ : e ≫ basedShapeTrace (targetPlane (C : Local.Diagram (j + 2)) x) (targetPoint C x)
      cornerBase_le_boundary squareFace squareFace_mem ≫ traceToBoundary _ _ = endsAtTurn x a)
  {β : pullback (forgetSign 0 (j + 1))
      (cappedTurn (j + 1) (Canon.InjectiveReplacement.obj C)) ⟶
    mapSpace (cellEdge (j + 1)) (Canon.InjectiveReplacement.obj C)}
  (φ : pullback β (mapSpace.precomp (cellEdgeι (j + 1)) (Canon.InjectiveReplacement.obj C)) ⟶
    mapSpace (birthBoundary (j + 1)).toDiagram (Canon.InjectiveReplacement.obj C))

/-- A based square at an aligned turn, as a configuration with a cap over the turns. -/
abbrev turnCapped := squareFillers x e hβ ≫
  atTurn (representableBoundaryι _) (extremumEnds (j + 1) _ true) x a ≫
    cappedConfigurationsι (representableBoundaryι _) (extremumEnds (j + 1) _ true) x

include hC in
/-- **At an aligned turn the components all of whose signed lifts extend are those of universal
caps**, when two signs read each configuration with a based square as old data whose corner is
that square in the plane. -/
theorem preimage_componentsOver_eq_universalBasedClasses (s : Bool)
    (hdata : ∀ w, ∃ D : ForcingData (cellIndex_eq_cubeIndex j) φ
        ((signLift (cappedTurn (j + 1) _) s).app (op ⦋0⦌) ((turnCapped x e a hβ).app _ w))
        ((signLift (cappedTurn (j + 1) _) !s).app (op ⦋0⦌) ((turnCapped x e a hβ).app _ w)),
      SSet.π₀.mk ((toCorner (plane j _)).app (op ⦋0⦌)
          ((cubeReading j (cubeFaces_pairOld_le j) _).app (op ⦋0⦌) D.old)) =
        SSet.π₀.mk ((toBasedCorner x e ≫ pullback.fst _ _ ≫
          mapSpace.postcomp _ (basedPlaneIncl j _ _)).app (op ⦋0⦌) w)) :
    SSet.mapπ₀ (squareFillers x e hβ) ⁻¹' (SSet.mapπ₀
      (atTurn (representableBoundaryι (cellIndex (j + 1 + (0 + 1)) (j + 1 + (0 + 1))))
        (extremumEnds (j + 1) _ true) x a) ⁻¹'
        componentsOver (representableBoundaryι _) (extremumEnds (j + 1) _ true) x
          (classesBelow (pullback.snd (forgetSign 0 (j + 1)) (cappedTurn (j + 1) _))
            (Set.range (SSet.mapπ₀ (pairFillers φ (birthBoundary (j + 1)).ι))))) =
      SSet.mapπ₀ (toBasedCorner x e) ⁻¹' universalBasedClasses hC x := by
  have hZ : IsInjectivelyFibrant (Canon.InjectiveReplacement.obj C) :=
    Canon.InjectiveReplacement.isInjectivelyFibrant fun K ↦ hC.kanComplex K.unop
  have := fibration_cappedTurn (k := j + 1)
    (Local.isTarget_replacement hC.isNFoldSegal.1 fun K ↦ hC.kanComplex K.unop)
  have := fibration_pairFillers (iD := (birthBoundary (j + 1)).ι) hZ φ
  have := Canon.fibration_pullback_fst (forgetSign 0 (j + 1))
    (cappedTurn (j + 1) (Canon.InjectiveReplacement.obj C))
  have : SSet.KanComplex (pullback (forgetSign 0 (j + 1))
      (cappedTurn (j + 1) (Canon.InjectiveReplacement.obj C)) : SSet.{0}) :=
    isFibrant_of_fibration (pullback.fst _ _)
  have hR := hC.replacement
  have hSS := hR.satisfiesCSS (Fin.last (j + 1)) le_rfl
  have hA : ∀ f, IsAdjointable
      (NUpleSimplicialSpace.cells 1 (plane j (Canon.InjectiveReplacement.obj C))) f :=
    isAdjointable_plane (hR.admitsAdjoints (j + 1) le_rfl (Nat.lt_succ_self _))
      (satisfiesCSS_plane_one j hSS)
  ext c
  obtain ⟨w, rfl⟩ := SSet.π₀.mk_surjective c
  obtain ⟨D, hcor⟩ := hdata w
  have hb : (mapSpace.precomp (shapeMap cornerBase_le_pairCorner) _).app (op ⦋0⦌)
      ((toBasedCorner x e ≫ pullback.fst _ _).app (op ⦋0⦌) w) =
      constVertex (shape cornerBase).toDiagram (targetPoint (C : Local.Diagram (j + 2)) x) := by
    rw [NatTrans.comp_app_apply, ← NatTrans.comp_app_apply (pullback.fst _ _), pullback.condition,
      NatTrans.comp_app_apply, HigherCat.const_app_vertex]
  simp only [componentsOver, Set.mem_preimage, SSet.mapπ₀_mk, universalBasedClasses,
    ← NatTrans.comp_app_apply, classesBelow_forgetSign, Set.mem_iInter]
  refine Iff.trans ?_ ((D.exists_pairs_iff hZ hR.isNFoldSegal hSS hA).trans
    ((iff_of_eq (congrArg (· ∈ _) hcor)).trans
      (mk_mem_capClasses_iff_of_based j _ hZ hR.isNFoldSegal hSS hA _ hb).symm))
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun h b ↦ ?_⟩
  · exact (mk_mem_range_mapπ₀_iff _ _).1 (h s)
  · exact (mk_mem_range_mapπ₀_iff _ _).1 (h !s)
  · rcases Bool.eq_or_eq_not b s with rfl | rfl
    exacts [(mk_mem_range_mapπ₀_iff _ _).2 h.1, (mk_mem_range_mapπ₀_iff _ _).2 h.2]

end TangleGeneral.DimensionOne
