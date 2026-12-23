import Canon.TangleGeneral.Assembly.Proofs.StepInstance
import Canon.TangleGeneral.Assembly.Proofs.StepPoleAlong
import Canon.TangleGeneral.Assembly.Proofs.StepPoleCornerMove
import Canon.TangleGeneral.Assembly.Proofs.StepPoleFibreValue
import Canon.TangleGeneral.Assembly.Proofs.StepPoleFrame
import Canon.TangleGeneral.Assembly.Proofs.StepPoleGlue
import Canon.TangleGeneral.Higher.Proofs.Pairs.ConnectedLifts

/-!
# Caps on the band of a step from the caps of the spheres

Over a lower pole at a round start of sheared frames theories on the sphere are the configurations,
and members on the boundary of the corner over the parameters of pairs start the move of the split
sphere.  So lifts there read the carried caps in their corners, and the values of the universal
caps on the band of a step are a trivial fibration once the caps of the spheres are known.

## Main results

* `TangleGeneral.Higher.rlp_bandCaps_of_sphereCaps`: **caps on the band of a step.**
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HomotopicalAlgebra HigherCat
  HigherBord HigherTangle
open SSet.modelCategoryQuillen
open Canon (mapSpace)
open TangleGeneral.Local (prism)
open TangleGeneral.Glued (elementDegree constPathCaps prismedOver graphOver)
open TangleGeneral.DimensionOne (classesBelow)
open TangleGeneral.Slices (forgetTime)
open TangleGeneral.Values (shape plane cube IsRoundStart poleFrame poleComparison cutMove)
open CobordismLow.Local (pairCorner cornerBoundary)

noncomputable section

namespace TangleGeneral.Higher

/-- A point over a point with a parameter lifts to the paths at this parameter. -/
theorem exists_constPath_lift {S T X Y : SSet.{0}} (f : S ⟶ T) (ρ : Y ⟶ T) (π : X ⟶ Y)
    (p : (pullback f ρ : SSet.{0}) _⦋0⦌) (z : X _⦋0⦌)
    (h : (pullback.snd f ρ).app (op ⦋0⦌) p = π.app (op ⦋0⦌) z) :
    ∃ l : (pullback (Glued.pathEndValue f) (π ≫ ρ) : SSet.{0}) _⦋0⦌,
      (pullback.snd (Glued.pathEndValue f) (π ≫ ρ)).app (op ⦋0⦌) l = z := by
  obtain ⟨l, -, hl⟩ := Types.exists_of_isPullback
    ((IsPullback.of_hasPullback (Glued.pathEndValue f) (π ≫ ρ)).map
      ((evaluation _ _).obj (op ⦋0⦌)))
    ((Glued.withConstPaths f).app (op ⦋0⦌) ((pullback.fst f ρ).app (op ⦋0⦌) p)) z (by
      simp only [evaluation_obj_map]
      rw [← NatTrans.comp_app_apply, Glued.withConstPaths_pathEndValue,
        ← NatTrans.comp_app_apply, pullback.condition, NatTrans.comp_app_apply, h,
        NatTrans.comp_app_apply])
  exact ⟨l, hl⟩

variable {c m : ℕ}
  (b : elementDegree (rowFrameSet (c + 1) (m + 1) (0 : Fin (m + 2)) : SSet.{0}) ⋙
      prism ((cube (c + 1 + m)).obj (shape cornerBoundary).toDiagram) ⟶
    (CategoryOfElements.map (shearedFrames (0 : Fin (m + 2)))).op ⋙
      timedBandLabels (k := c + 1) (n := m + 1) (smoothFrameSet (c + 1) (m + 1)).ι capBandPlanes)

set_option maxHeartbeats 1000000 in
-- The fibres over the band of caps unfold slowly.
/-- **The caps on the band of a step are a trivial fibration**, from the caps of the spheres, when
configurations with constant paths read the corners glued from members which start the move of the
split sphere at round frames. -/
theorem rlp_bandCaps_of_sphereCaps (hQ : Values.SphereCaps c m)
    (hb : ∀ (s : (rowFrameSet (c + 1) (m + 1) (0 : Fin (m + 2)) : SSet.{0}) _⦋0⦌) (t) (ht) (e)
      (he : IsRoundStart (poleFrame t) e) (d),
      SSet.ι₀ ≫ (cutMove c m).app d =
        (poleMemberAlong (smoothFrameSet (c + 1) (m + 1)).ι capBandPlanes b s (t := t) ht ≫
          Functor.whiskerLeft (forgetTime (c + 1) (m + 1)) (poleComparison he)).app d)
    {C : NUpleSimplicialSpace.{0} (c + 1 + (m + 1 + 1))} (hC : IsTangleTarget (c + 1) C)
    (r : pullback (pairLabel (k := c + 1) (0 : Fin (m + 2)))
        (pullback.fst (stepBoundary (k := c + 1) (n := m + 1)
          (smoothFrameSet (c + 1) (m + 1)).ι capBandPlanes
          (capBoundaryMembers (c + 1) (m + 1)) (Canon.InjectiveReplacement.obj C))
          (mapSpace.precomp (representableBoundaryι _) (Canon.InjectiveReplacement.obj C)) ≫
            stepLabel (k := c + 1) (n := m + 1) (smoothFrameSet (c + 1) (m + 1)).ι capBandPlanes
              (capBoundaryMembers (c + 1) (m + 1)) (Canon.InjectiveReplacement.obj C)) ⟶
      mapSpace (shape pairCorner).toDiagram
        (plane (c + 1 + m) (Canon.InjectiveReplacement.obj C)))
    (hr : IsGlueReading (shearedFrames (0 : Fin (m + 2)))
      (Glued.singOverLabel (prismedOver (timedBandLabels (k := c + 1) (n := m + 1)
        (smoothFrameSet (c + 1) (m + 1)).ι capBandPlanes)) (Canon.InjectiveReplacement.obj C))
      (Glued.singOverValue (Canon.InjectiveReplacement.obj C)
        (graphOver (capBoundaryMembers (c + 1) (m + 1))))
      (Glued.singOverAlong (shearedFrames (0 : Fin (m + 2)))
        (P := prismedOver (timedBandLabels (k := c + 1) (n := m + 1)
          (smoothFrameSet (c + 1) (m + 1)).ι capBandPlanes))
        (graphOver (D := (CategoryOfElements.map (shearedFrames (0 : Fin (m + 2)))).op ⋙
          timedBandLabels (k := c + 1) (n := m + 1) (smoothFrameSet (c + 1) (m + 1)).ι
            capBandPlanes) b) (Canon.InjectiveReplacement.obj C))
      (constPathCaps (shearedFrames (0 : Fin (m + 2))) _ ≫ r))
    (y : C.Obj) : (MorphismProperty.monomorphisms SSet.{0}).rlp
      (timedBandCaps (k := c + 1) (n := m + 1) (smoothFrameSet (c + 1) (m + 1)).ι capBandPlanes C y
          (Glued.bandPart_le_discPart _ _) (capDiscsProj (c + 1) (m + 1))
          (representableBoundaryι (cellIndex (c + 1 + (m + 1) + 1) (c + 1 + (m + 1) + 1)))
          (capBoundaryMembers (c + 1) (m + 1))
          (classesBelow (pullback.snd (pairLabel (k := c + 1) (0 : Fin (m + 2))) _)
            (unitCorners hC r)) ≫
        timedBandValues (k := c + 1) (n := m + 1) (smoothFrameSet (c + 1) (m + 1)).ι capBandPlanes
          capBandLabel (fun _ ↦ rfl) C y (Glued.bandPart_le_labPart _ _)
          (Glued.bandPart_le_discPart _ _) (capDiscsProj (c + 1) (m + 1))
          (capLabelRead (c + 1) (m + 1)) (capBandIso (c + 1) (m + 1))
          (capBandIso_proj (c + 1) (m + 1)) homOfLE_capLabelRead) := by
  let q := (smoothFrameSet (c + 1) (m + 1)).ι
  let Z := Canon.InjectiveReplacement.obj C
  let x := imageObj (Canon.InjectiveReplacement.unit C) y
  have hf : Canon.IsInjectivelyFibrant Z :=
    Canon.InjectiveReplacement.isInjectivelyFibrant fun d ↦ hC.kanComplex d.unop
  have hY := Values.isPlane_basedPlane (c + 1 + m) x hf hC.replacement.isNFoldSegal
    (hC.replacement.satisfiesCSS (Fin.last (c + 1 + m + 1)) (Nat.le_add_right (c + 1) (m + 1)))
  have : SSet.KanComplex (Values.basedSphere c m Z x) :=
    (Values.kanComplex_basedTheories c m Z x hf).1
  refine rlp_timedBandCaps q capBandPlanes capBandLabel (fun _ ↦ rfl) y _ _ _ _ _ _ _
    (capBoundaryMembers (c + 1) (m + 1)) (pairLabel (k := c + 1) (0 : Fin (m + 2))) r hC
    (Values.sphereBoundary c m Z x) (Values.sphereBoundary_base c m Z x) fun s ↦ ?_
  -- eliminators throughout, as case analysis unfolds the band here
  refine (exists_lowerPole s).elim fun s₀ h ↦ h.elim fun e hse ↦ ?_
  let t := (bandFrame (c + 1) m).app (op ⦋0⦌)
    (lowerPole e ((shearedFrames (0 : Fin (m + 2))).app (op ⦋0⦌) s₀))
  have ht : (shearedFrames (0 : Fin (m + 2))).app (op ⦋0⦌) s₀ = t := (bandPole_proj _ _).symm
  have he : IsRoundStart (poleFrame t) e := ht ▸ hse.2
  have hw : ((capBandIso (c + 1) (m + 1)).inv.app (op ⦋0⦌)
      (lowerPole e ((shearedFrames (0 : Fin (m + 2))).app (op ⦋0⦌) s₀))).1 =
      (TopCat.toSSetObj₀Equiv (X := TopCat.of (CapSphere (m + 1)))).symm
        ((Values.roundHomeo e).symm (Values.southPole (m + 1))) :=
    congrArg Prod.fst (ConcreteCategory.congr_hom
      (NatTrans.congr_app (capBandIso (c + 1) (m + 1)).hom_inv_id (op ⦋0⦌)) _)
  have hp : Values.roundHomeo e (ContinuousMap.const PUnit.{1}
      ((Values.roundHomeo e).symm (Values.southPole (m + 1))) PUnit.unit.{1}) ∈
      Values.offPole (m + 1) (Values.southPole (m + 1)) := by
    rw [ContinuousMap.const_apply, Homeomorph.apply_symm_apply]
    exact Values.mem_offPole_self _ _
  let f₀ := roundConfigurations he C y
  let H := roundHomotopy (c := c) (m := m) C y
  refine ⟨_, hse.1, f₀, H, ι₀_roundHomotopy he C y, ι₁_roundHomotopy C y,
    isWeakEquivalence_roundConfigurations he C y hC.isNFoldSegal.1
      (fun d ↦ hC.kanComplex d.unop), fun z₀ ↦ ?_,
    isWeakEquivalence_capPairs_fibreValue q capBandPlanes capBandLabel (fun _ ↦ rfl) y _ _ _ _
      (capBandIso (c + 1) (m + 1)) (capBandIso_proj (c + 1) (m + 1)) homOfLE_capLabelRead _
      (ContinuousMap.const PUnit.{1} ((Values.roundHomeo e).symm (Values.southPole (m + 1))))
      ((map_pointVertex _).trans hw.symm) (Values.roundHomeo e) (spherePlane_roundHomeo he) hp
      hQ hC hY⟩
  intro β₀ ρ₀ incl w₀ κ z'
  have : SSet.KanComplex (mapSpace (HigherCat.representableBoundary.{0}
      (HigherCat.cellIndex (c + 1 + m + 2) (c + 1 + m + 2))) Z) := mapSpace.kanComplex hf
  have : Fibration κ := mapSpace.fibration_precomp _ hf
  refine (CobordismGeneral.Values.exists_lift_track (p := κ)
    (ι₀_roundHomotopy he C y) (ι₁_roundHomotopy C y) z₀).elim fun z₁ hz₁ ↦
      hz₁.elim fun e₁ h₁ ↦ ?_
  let β := pullback.fst (timedFibreLabel q capBandPlanes C y) (SSet.const (X := Δ[0]) t) ≫
    incl ≫ β₀
  let g := Glued.singOverAlong (shearedFrames (0 : Fin (m + 2)))
    (P := prismedOver (timedBandLabels (k := c + 1) (n := m + 1) q capBandPlanes))
    (graphOver (D := (CategoryOfElements.map (shearedFrames (0 : Fin (m + 2)))).op ⋙
      timedBandLabels (k := c + 1) (n := m + 1) q capBandPlanes) b) Z
  let P₁ := poleAlong q capBandPlanes s₀ ht C y
  let p : Values.basedSphere c m Z x ⟶ pullback (shearedFrames (0 : Fin (m + 2))) ρ₀ := f₀ ≫ P₁
  have hP₁ : P₁ ≫ pullback.snd (shearedFrames (0 : Fin (m + 2))) ρ₀ = pullback.fst _ _ ≫ incl :=
    pullback.lift_snd _ _ _
  have hstart : p ≫ g = pullback.fst _ _ ≫ mapSpace.precomp (poleMemberAlong q capBandPlanes b
      s₀ ht ≫ Functor.whiskerLeft (forgetTime (c + 1) (m + 1)) (poleComparison he)) Z := by
    refine ((Category.assoc f₀ P₁ g).trans ((Category.assoc _ _ _).trans
      (congrArg (sphereSlice _ _ _ _ _ C y ≫ ·)
        (poleConfigurations_along q capBandPlanes b s₀ ht C y)))).trans ?_
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (pullback.lift_fst _ _ _)).trans
      ((Category.assoc _ _ _).trans (congrArg (pullback.fst _ _ ≫ ·) ?_)))
    exact (mapSpace.precomp_comp _ _ _).symm
  let μ : pullback w₀ κ ⟶ pullback β κ := pullback.map w₀ κ β κ f₀ (𝟙 _) (𝟙 _)
    (Category.comp_id _) ((Category.id_comp _).trans (Category.comp_id _).symm).symm
  let ν : pullback β κ ⟶ pullback β₀ κ :=
    DimensionOne.cappedAt (timedFibreLabel q capBandPlanes C y) (incl ≫ β₀) κ t ≫
      pullback.map (incl ≫ β₀) κ β₀ κ incl (𝟙 _) (𝟙 _) (Category.comp_id _)
        ((Category.id_comp _).trans (Category.comp_id _).symm).symm
  have hν₁ : ν ≫ pullback.fst β₀ κ = pullback.fst β κ ≫ pullback.fst _ _ ≫ incl :=
    (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ incl) (pullback.lift_fst _ _ _)).trans
        (Category.assoc _ _ _))))
  have hν₂ : ν ≫ pullback.snd β₀ κ = pullback.snd β κ :=
    (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((pullback.lift_snd _ _ _).trans
      (Category.comp_id _))).trans ((pullback.lift_snd _ _ _).trans (Category.comp_id _)))
  have hz' : z' = ν.app (op ⦋0⦌) (μ.app (op ⦋0⦌) z₀) := rfl
  have hfst : (μ ≫ ν) ≫ pullback.fst β₀ κ = pullback.fst w₀ κ ≫ p ≫ pullback.snd _ ρ₀ :=
    (Category.assoc _ _ _).trans ((congrArg (μ ≫ ·) hν₁).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) (pullback.lift_fst _ _ _)).trans ((Category.assoc _ _ _).trans
        (congrArg (pullback.fst w₀ κ ≫ ·)
          (((Category.assoc f₀ P₁ _).trans (congrArg (f₀ ≫ ·) hP₁)).symm))))))
  have hsnd : (μ ≫ ν) ≫ pullback.snd β₀ κ = pullback.snd w₀ κ :=
    (Category.assoc _ _ _).trans ((congrArg (μ ≫ ·) hν₂).trans
      ((pullback.lift_snd _ _ _).trans (Category.comp_id _)))
  have hz : (pullback.fst β₀ κ).app (op ⦋0⦌) ((μ ≫ ν).app (op ⦋0⦌) z₀) =
      (p ≫ pullback.snd (shearedFrames (0 : Fin (m + 2))) ρ₀).app (op ⦋0⦌)
        ((pullback.fst w₀ κ).app (op ⦋0⦌) z₀) :=
    ((NatTrans.comp_app_apply (μ ≫ ν) (pullback.fst β₀ κ) _ z₀).symm.trans
      (ConcreteCategory.congr_hom (NatTrans.congr_app hfst (op ⦋0⦌)) z₀)).trans
        (NatTrans.comp_app_apply (pullback.fst w₀ κ) (p ≫ pullback.snd _ ρ₀) _ z₀)
  have hz₂ : (pullback.snd β₀ κ).app (op ⦋0⦌) ((μ ≫ ν).app (op ⦋0⦌) z₀) =
      (pullback.snd w₀ κ).app (op ⦋0⦌) z₀ :=
    (NatTrans.comp_app_apply (μ ≫ ν) (pullback.snd β₀ κ) _ z₀).symm.trans
      (ConcreteCategory.congr_hom (NatTrans.congr_app hsnd (op ⦋0⦌)) z₀)
  have hv : z' = (μ ≫ ν).app (op ⦋0⦌) z₀ := hz'.trans (NatTrans.comp_app_apply μ ν _ z₀).symm
  have hread := π₀_mk_straightLifts_eq_cellCorner (shearedFrames (0 : Fin (m + 2))) ρ₀ β₀ g hr
    (fun a b ↦ π₀_mk_eq_pairLabel _ a b) (Values.sphereBoundary c m Z x)
    (Values.sphereBoundary_base c m Z x) p (w := w₀) (H := H) (ι₀_roundHomotopy he C y)
    (G := Values.cornerPath c m Z x (cutMove c m))
    (Values.cornerPath_restrict c m Z x (Values.cutMove_sides c m))
    ((Values.ι₀_cornerPath c m Z x (hb s₀ t ht e he)).trans hstart.symm)
    (Values.ι₁_cornerPath c m Z x Values.cutMove_one) z₀ z₁ e₁ h₁.1 h₁.2
    (z := (μ ≫ ν).app (op ⦋0⦌) z₀) hz hz₂
  refine ⟨z₁, e₁, h₁.1, h₁.2, fun l hl ↦ hread l (hl.trans hv), ?_⟩
  exact (exists_constPath_lift (shearedFrames (0 : Fin (m + 2))) ρ₀ (pullback.fst β₀ κ)
    (p.app (op ⦋0⦌) ((pullback.fst w₀ κ).app (op ⦋0⦌) z₀)) ((μ ≫ ν).app (op ⦋0⦌) z₀)
    ((NatTrans.comp_app_apply p (pullback.snd _ ρ₀) _ _).symm.trans hz.symm)).elim
      fun l hl ↦ ⟨l, hl.trans hv.symm⟩

end TangleGeneral.Higher

end
