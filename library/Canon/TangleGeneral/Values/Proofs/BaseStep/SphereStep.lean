import Canon.TangleGeneral.Values.Proofs.BaseStep.Recursion
import Canon.TangleGeneral.Values.Proofs.Hemispheres.SphereGlue
import Canon.TangleGeneral.Values.Proofs.Pointed.Universal

/-!
# The caps of the boundary spheres by recursion on the dimension

Theories on a boundary sphere read as boundaries of caps in the based plane of a target, and the
invariant of a dimension is that those with a universal cap are the theories on the lower half.
It passes to the next dimension along the reading of the band, and starts from the based universal
caps, which are based edges by their left one.

## Main definitions

* `TangleGeneral.Values.SphereCaps c m`: the invariant.

## Main results

* `TangleGeneral.Values.SphereCaps.isWeakEquivalence_succ`: **the recursion**.
* `TangleGeneral.Values.isWeakEquivalence_capPairs_based`: based boundaries with universal caps.
* `TangleGeneral.Values.isWeakEquivalence_sphereCaps_zero`: **its start**.
-/

open CategoryTheory Simplicial Opposite Limits HigherCat HomotopicalAlgebra
  SSet.modelCategoryQuillen
open HigherBord HigherTangle
open TangleGeneral.Labels TangleGeneral.Slices
open CobordismLow.Local (capPairs pairCorner cornerBoundary cornerBoundary_le
  cornerLeft_le cornerSides_le)
open CobordismLow.DimensionTwo (DualPart.cellIndex DualPart.IsAdjointable)
open Canon (mapSpace componentsSubcomplex componentsLift)

noncomputable section

namespace TangleGeneral.Values

/-- **The invariant**: in every injectively fibrant target the boundaries read from theories on
the sphere, with universal caps, are by restriction the theories on the lower half. -/
def SphereCaps (c m : ℕ) : Prop :=
  ∀ (X : Local.Diagram (c + 1 + m + 2)), IsTangleTarget (c + 1) X →
    Canon.IsInjectivelyFibrant X → ∀ (x : NUpleSimplicialSpace.Obj X)
      (hY : IsPlane (basedPlane (c + 1 + m) X x)),
      Canon.IsWeakEquivalence ((capPairs (sphereBoundary c m X x)
        (mapSpace.precomp (shapeMap cornerBoundary_le) _) (capClasses hY)).ι ≫
          pullback.fst _ _ ≫ restrictToHalf c m X x _ (bandSub_le_south c (m + 1)))

section Instances

variable (c m : ℕ)

/-- The empty tangles of the sphere have no two simplices with the same intervals. -/
instance mono_emptySphereSlices : Mono (emptySphereSlices c m) :=
  Canon.mono_whiskerLeft (emptyLabelled (pathStart (spherePlane c (m + 1)))) inferInstance

/-- Nor do those of a half. -/
theorem mono_emptyHalfSlices (v : RadiusSphere (m + 1))
    (h : labelSub (pathStart (spherePlane c (m + 1))) (bandLabels c (m + 1)) ≤
      halfSub c (m + 1) v) : Mono (emptyHalfSlices c m v h) :=
  mono_of_mono_fac (emptyHalfSlices_ι c m v h)

/-- Nor do those of the band. -/
theorem mono_emptyBandSlices : Mono (emptyBandSlices c m) :=
  have hh := mono_emptyHalfSlices c m _ (bandSub_le_south c (m + 1))
  have : Mono (emptyBandSlices c m ≫ Functor.whiskerLeft (forgetTime (c + 1) (m + 1))
      (Local.Sub.homOfLE (bandSub_le_south c (m + 1)))) :=
    (congrArg Mono (Functor.whiskerLeft_comp (forgetTime (c + 1) (m + 1)) (emptyBand c (m + 1))
      (Local.Sub.homOfLE (bandSub_le_south c (m + 1))))).mp hh
  mono_of_mono (emptyBandSlices c m) (Functor.whiskerLeft (forgetTime (c + 1) (m + 1))
    (Local.Sub.homOfLE (bandSub_le_south c (m + 1))))

variable (X : Local.Diagram (c + 1 + m + 2)) (x : NUpleSimplicialSpace.Obj X)

/-- The spaces of based theories are Kan complexes. -/
theorem kanComplex_basedTheories (hX : Canon.IsInjectivelyFibrant X) :
    SSet.KanComplex (basedSphere c m X x) ∧
      SSet.KanComplex (basedHalf c m X x _ (bandSub_le_south c (m + 1))) ∧
      SSet.KanComplex (basedHalf c m X x _ (bandSub_le_north c (m + 1))) ∧
      SSet.KanComplex (basedBand c m X x) :=
  have := mono_emptyHalfSlices c m _ (bandSub_le_south c (m + 1))
  have := mono_emptyHalfSlices c m _ (bandSub_le_north c (m + 1))
  have := mono_emptyBandSlices c m
  ⟨kanComplex_strictBased X x hX, kanComplex_strictBased X x hX, kanComplex_strictBased X x hX,
    kanComplex_strictBased X x hX⟩

end Instances

/-- **The recursion.**  The invariant passes to the next dimension, given the triangle of the band,
the membership of the corners of the halves and the reading of the band in the sphere of the
reversed truncation with homotopic boundaries. -/
theorem SphereCaps.isWeakEquivalence_succ {c m : ℕ} (hQ : SphereCaps c m)
    {X : Local.Diagram (c + 1 + (m + 1) + 2)} (hX : IsTangleTarget (c + 1) X)
    (hf : Canon.IsInjectivelyFibrant X) (hT : Local.IsTarget X)
    (hloc : Local.IsLocal (Local.Sub.union (halfSub c (m + 1 + 1) (southPole (m + 1 + 1)))
      (halfSub c (m + 1 + 1) (northPole (m + 1 + 1)))).ι)
    (x : NUpleSimplicialSpace.Obj X) (hY : IsPlane (basedPlane (c + 1 + (m + 1)) X x))
    {τW : basedBand c (m + 1) X x ⟶
      (bottomPlane (basedSolid (c + 1 + m) X x)).obj (op (DualPart.cellIndex 2 0))}
    (hτW : ∀ v : Fin 2, τW ≫ (bottomPlane (basedSolid (c + 1 + m) X x)).map
        (triangleVertex (![0, 2] v)) =
      SSet.const (objPoint (bottomPoint _ (basedSolidPoint (c + 1 + m) X x)) _))
    (hlong : τW ≫ (bottomPlane (basedSolid (c + 1 + m) X x)).map (triangleEdge 1) =
      bandValue c (m + 1) X x ≫
        (eqToHom (congrArg Sigma.fst (basedPlane_pointed_succ (c + 1 + m) X x))).app _ ≫
          lowerVertex _ (basedSolidPoint (c + 1 + m) X x))
    (hlow : ∀ d : basedHalf c (m + 1) X x _ (bandSub_le_south c (m + 1 + 1)) ⟶
        mapSpace (shape pairCorner).toDiagram (bottomPlane (basedSolid (c + 1 + m) X x)),
      d ≫ mapSpace.precomp (shapeMap cornerBoundary_le) _ =
        restrictToBand c (m + 1) X x _ _ ≫ boundaryReading τW hτW →
      d ≫ faceEval squareFace squareFace_mem = lowerValue c (m + 1) X x ≫
        (eqToHom (congrArg Sigma.fst (basedPlane_pointed_succ (c + 1 + m) X x))).app _ ≫
          lowerSquare _ (basedSolidPoint (c + 1 + m) X x) →
      ∀ (hb : IsPlane (bottomPlane (basedSolid (c + 1 + m) X x))) z,
        SSet.π₀.mk (d.app (op ⦋0⦌) z) ∈ capClasses hb)
    (hmem : ∀ ρ : basedHalf c (m + 1) X x _ (bandSub_le_north c (m + 1 + 1)) ⟶
        pullback (boundaryReading
          (Y := Values.reverse 1 (bottomPlane (basedSolid (c + 1 + m) X x))) τW
          (reverse_outer_vertices hτW)) (reverseBoundaryMap (basedSolid (c + 1 + m) X x)),
      ρ ≫ pullback.fst _ _ = restrictToBand c (m + 1) X x _ _ →
      ρ ≫ pullback.snd _ _ ≫ faceEval squareFace squareFace_mem = upperValue c (m + 1) X x ≫
        (eqToHom (congrArg Sigma.fst (basedPlane_pointed_succ (c + 1 + m) X x))).app _ ≫
          loopSquare _ (basedSolidPoint (c + 1 + m) X x) →
      ∀ (hb : IsPlane (Values.reverse 1 (bottomPlane (basedSolid (c + 1 + m) X x)))) z,
        SSet.π₀.mk ((ρ ≫ pullback.snd _ _).app (op ⦋0⦌) z) ∈ capClasses hb)
    {e : basedBand c (m + 1) X x ⟶
      basedSphere c m (reversedTruncation X) (truncationBase X x)}
    (he : Canon.IsWeakEquivalence e)
    (hg : Canon.IsHomotopic
      (boundaryReading (Y := Values.reverse 1 (bottomPlane (basedSolid (c + 1 + m) X x))) τW
          (reverse_outer_vertices hτW) ≫
        mapSpace.postcomp _ (bottomPlaneReverseIso (c + 1 + m) X x).hom)
      (e ≫ sphereBoundary c m (reversedTruncation X) (truncationBase X x)))
    (hup : Canon.IsWeakEquivalence (restrictToBand c (m + 1) X x _
        (bandSub_le_north c (m + 1 + 1)) ≫ e ≫
      restrictToHalf c m (reversedTruncation X) (truncationBase X x) _
        (bandSub_le_south c (m + 1)))) :
    Canon.IsWeakEquivalence ((capPairs (sphereBoundary c (m + 1) X x)
      (mapSpace.precomp (shapeMap cornerBoundary_le) _) (capClasses hY)).ι ≫
        pullback.fst _ _ ≫ restrictToHalf c (m + 1) X x _ (bandSub_le_south c (m + 1 + 1))) := by
  obtain ⟨hT', hf'⟩ := isTangleTarget_reversedTruncation hX hf
  obtain ⟨_, _, _, _⟩ := kanComplex_basedTheories c (m + 1) X x hf
  obtain ⟨_, -, -, -⟩ :=
    kanComplex_basedTheories c m (reversedTruncation X) (truncationBase X x) hf'
  have := fibration_restrictToBand c (m + 1) X x hf _ (bandSub_le_south c (m + 1 + 1))
  exact isWeakEquivalence_capPairs_basedPlane_of_below (j := c + 1 + m) hX hf
    ((Nat.le_add_right _ _).trans (Nat.le_succ _)) x hY
    (sphereValue_base c (m + 1) X x) (lowerValue_base c (m + 1) X x)
    (upperValue_base c (m + 1) X x) (lowerValue_band c (m + 1) X x)
    (upperValue_band c (m + 1) X x) (restrictToHalf_band c (m + 1) X x)
    (isWeakEquivalence_pullback_lift_restrictToHalf c (m + 1) X x hT hloc)
    (sphereValue_south c (m + 1) X x) (sphereValue_north c (m + 1) X x) hτW hlong hlow hmem
    (fun hY' ↦ hQ _ hT' hf' _ hY') he hg hup

/-- The value of based maps at a face does not depend on the shape in which the face is read. -/
theorem basedFaceEval_fst {N : ℕ} {K : Fin N → SimplexCategory} {b s t : Faces K}
    {J : (Fin N → SimplexCategory)ᵒᵖ} {Y : Local.Diagram N} (y : NUpleSimplicialSpace.Obj Y)
    (hbs : b ≤ s) (f : op K ⟶ J) (h : labelledFace f ∈ s) (h' : labelledFace f ∈ t) :
    basedFaceEval Y y hbs f h ≫ (pullback.fst (mapSpace.precomp (faceTrace b f h').ι Y)
        (SSet.const (constVertex (faceTrace b f h').toDiagram y)) : basedFace Y y b f h' ⟶ _) =
      pullback.fst _ _ ≫ mapSpace.precomp (faceMap f h) Y :=
  pullback.lift_fst _ _ _

/-- The left short edge lies in the boundary. -/
theorem leftEdge_mem_boundary : labelledFace (topEdge 1 2 (by decide)) ∈ cornerBoundary :=
  cornerLeft_le.trans cornerSides_le topEdge_mem_cornerLeft

section Based

variable {Y : Local.Diagram 2} (hY : IsPlane Y) (y : NUpleSimplicialSpace.Obj Y)

/-- The based boundaries with universal caps. -/
abbrev basedCapPairs : SSet.Subcomplex (pullback
    (pullback.fst _ _ : basedMaps cornerBase_le_boundary Y y ⟶ _)
    (mapSpace.precomp (shapeMap cornerBoundary_le) Y)) :=
  capPairs (pullback.fst _ _ : basedMaps cornerBase_le_boundary Y y ⟶ _)
    (mapSpace.precomp (shapeMap cornerBoundary_le) Y) (capClasses hY)

/-- The cap of a based boundary with a universal cap. -/
def pairCap : (basedCapPairs hY y : SSet.{0}) ⟶
    (componentsSubcomplex _ (capClasses hY) : SSet.{0}) :=
  componentsLift (capClasses hY) ((basedCapPairs hY y).ι ≫ pullback.snd _ _) fun z ↦ by
    rw [NatTrans.comp_app_apply, ← SSet.mapπ₀_mk]
    exact Canon.π₀_mk_mem_of_componentsSubcomplex _ z

/-- It has the boundary. -/
theorem pairCap_boundary : pairCap hY y ≫ (componentsSubcomplex _ (capClasses hY)).ι ≫
      mapSpace.precomp (shapeMap cornerBoundary_le) Y =
    (basedCapPairs hY y).ι ≫ pullback.fst _ _ ≫ pullback.fst _ _ := by
  rw [pairCap, Canon.componentsLift_ι_assoc, Category.assoc, ← pullback.condition]

/-- **Based boundaries with universal caps as based universal caps.** -/
def pairsToCaps : (basedCapPairs hY y : SSet.{0}) ⟶ basedUniversalCaps hY y :=
  pullback.lift (pairCap hY y) ((basedCapPairs hY y).ι ≫ pullback.fst _ _ ≫ pullback.snd _ _) (by
    rw [show shapeMap cornerBase_le_pairCorner =
        shapeMap cornerBase_le_boundary ≫ shapeMap cornerBoundary_le from rfl,
      mapSpace.precomp_comp, reassoc_of% pairCap_boundary hY y, pullback.condition,
      Category.assoc, Category.assoc])

/-- They are the based universal caps. -/
theorem isIso_pairsToCaps : IsIso (pairsToCaps hY y) := by
  let b : basedUniversalCaps hY y ⟶ basedMaps cornerBase_le_boundary Y y :=
    pullback.lift (pullback.fst _ _ ≫ (componentsSubcomplex _ _).ι ≫
      mapSpace.precomp (shapeMap cornerBoundary_le) Y) (pullback.snd _ _) (by
        rw [Category.assoc, Category.assoc, ← mapSpace.precomp_comp]
        exact pullback.condition)
  let i := componentsLift (SSet.mapπ₀ (pullback.snd
      (pullback.fst _ _ : basedMaps cornerBase_le_boundary Y y ⟶ _)
      (mapSpace.precomp (shapeMap cornerBoundary_le) Y)) ⁻¹' capClasses hY)
    (pullback.lift b (pullback.fst _ _ ≫ (componentsSubcomplex _ _).ι)
      ((pullback.lift_fst _ _ _).trans (Category.assoc _ _ _).symm)) fun z ↦ by
    rw [Set.mem_preimage, SSet.mapπ₀_mk, ← NatTrans.comp_app_apply, pullback.lift_snd,
      NatTrans.comp_app_apply]
    exact Canon.π₀_mk_mem_of_componentsSubcomplex _ _
  have hi : i ≫ (basedCapPairs hY y).ι = pullback.lift b
      (pullback.fst _ _ ≫ (componentsSubcomplex _ _).ι)
      ((pullback.lift_fst _ _ _).trans (Category.assoc _ _ _).symm) :=
    Canon.componentsLift_ι _ _ _
  refine ⟨i, ?_, ?_⟩
  · refine (cancel_mono (basedCapPairs hY y).ι).1 ?_
    rw [Category.assoc, hi, Category.id_comp]
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, pullback.lift_fst]
      refine pullback.hom_ext ?_ ?_
      · rw [Category.assoc, pullback.lift_fst, pairsToCaps, pullback.lift_fst_assoc,
          pairCap_boundary, Category.assoc]
      · rw [Category.assoc, pullback.lift_snd, pairsToCaps, pullback.lift_snd, Category.assoc]
    · rw [Category.assoc, pullback.lift_snd, pairsToCaps, pullback.lift_fst_assoc, pairCap,
        Canon.componentsLift_ι]
  · refine pullback.hom_ext ((cancel_mono (componentsSubcomplex _ _).ι).1 ?_) ?_
    · rw [Category.assoc, Category.assoc, pairsToCaps, pullback.lift_fst_assoc, pairCap,
        Canon.componentsLift_ι, reassoc_of% hi, pullback.lift_snd, Category.id_comp]
    · rw [Category.assoc, pairsToCaps, pullback.lift_snd, reassoc_of% hi,
        pullback.lift_fst_assoc, pullback.lift_snd, Category.id_comp]

/-- **Based boundaries with universal caps are based edges** by the left short edge. -/
theorem isWeakEquivalence_capPairs_based
    (hadj : ∀ f, DualPart.IsAdjointable (NUpleSimplicialSpace.cells 1 Y) f) :
    Canon.IsWeakEquivalence ((basedCapPairs hY y).ι ≫ pullback.fst _ _ ≫
      basedFaceEval Y y cornerBase_le_boundary _ leftEdge_mem_boundary) := by
  have e : pairsToCaps hY y ≫ capLeftEdge hY y = (basedCapPairs hY y).ι ≫ pullback.fst _ _ ≫
      basedFaceEval Y y cornerBase_le_boundary _ leftEdge_mem_boundary := by
    refine pullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
    simp only [Category.assoc]
    refine (congrArg (pairsToCaps hY y ≫ ·) (pullback.lift_fst _ _ _)).trans ?_
    rw [pairsToCaps, pullback.lift_fst_assoc,
      show faceMap _ (cornerLeft_le_pairCorner topEdge_mem_cornerLeft) =
        faceMap _ leftEdge_mem_boundary ≫ shapeMap cornerBoundary_le from rfl,
      mapSpace.precomp_comp, reassoc_of% pairCap_boundary hY y]
    exact Eq.symm ((Category.assoc _ _ _).trans (congrArg ((basedCapPairs hY y).ι ≫ ·)
      ((Category.assoc _ _ _).trans (congrArg (pullback.fst _ _ ≫ ·) (basedFaceEval_fst y
        cornerBase_le_boundary _ leftEdge_mem_boundary topEdge_mem_cornerLeft)))))
  rw [← e]
  have := isIso_pairsToCaps hY y
  exact (Canon.IsWeakEquivalence.of_isIso (pairsToCaps hY y)).comp
    (isWeakEquivalence_capLeftEdge_of_adjointable hY hadj y)

/-- The spaces of based boundaries are Kan complexes. -/
theorem kanComplex_basedMaps_boundary (hf : Canon.IsInjectivelyFibrant Y) :
    SSet.KanComplex (basedMaps cornerBase_le_boundary Y y) :=
  have := mapSpace.fibration_precomp (shapeMap cornerBase_le_boundary) hf
  have : SSet.KanComplex (Δ[0] : SSet.{0}) := kanComplex_stdSimplex_zero
  have : Fibration (pullback.snd (mapSpace.precomp (shapeMap cornerBase_le_boundary) Y)
      (SSet.const (constVertex (shape cornerBase).toDiagram y) : Δ[0] ⟶ _)) :=
    Canon.fibration_pullback_snd _ _
  isFibrant_of_fibration (pullback.snd (mapSpace.precomp (shapeMap cornerBase_le_boundary) Y)
    (SSet.const (constVertex (shape cornerBase).toDiagram y) : Δ[0] ⟶ _))

end Based

/-- **The start of the recursion**, given the triangle of the band, the membership of the corners
of the halves and the reading of the band in the based boundaries of the reversed truncation. -/
theorem isWeakEquivalence_sphereCaps_zero {c : ℕ}
    {X : Local.Diagram (c + 1 + 0 + 2)} (hX : IsTangleTarget (c + 1) X)
    (hf : Canon.IsInjectivelyFibrant X) (hT : Local.IsTarget X)
    (hloc : Local.IsLocal (Local.Sub.union (halfSub c 1 (southPole 1))
      (halfSub c 1 (northPole 1))).ι)
    (x : NUpleSimplicialSpace.Obj X) (hY : IsPlane (basedPlane (c + 1 + 0) X x))
    {τW : basedBand c 0 X x ⟶ (bottomPlane (basedSolid c X x)).obj (op (DualPart.cellIndex 2 0))}
    (hτW : ∀ v : Fin 2,
      τW ≫ (bottomPlane (basedSolid c X x)).map (triangleVertex (![0, 2] v)) =
      SSet.const (objPoint (bottomPoint _ (basedSolidPoint c X x)) _))
    (hlong : τW ≫ (bottomPlane (basedSolid c X x)).map (triangleEdge 1) = bandValue c 0 X x ≫
      (eqToHom (congrArg Sigma.fst (basedPlane_pointed_succ c X x))).app _ ≫
        lowerVertex _ (basedSolidPoint c X x))
    (hlow : ∀ d : basedHalf c 0 X x _ (bandSub_le_south c 1) ⟶
        mapSpace (shape pairCorner).toDiagram (bottomPlane (basedSolid c X x)),
      d ≫ mapSpace.precomp (shapeMap cornerBoundary_le) _ =
        restrictToBand c 0 X x _ _ ≫ boundaryReading τW hτW →
      d ≫ faceEval squareFace squareFace_mem = lowerValue c 0 X x ≫
        (eqToHom (congrArg Sigma.fst (basedPlane_pointed_succ c X x))).app _ ≫
          lowerSquare _ (basedSolidPoint c X x) →
      ∀ (hb : IsPlane (bottomPlane (basedSolid c X x))) z,
        SSet.π₀.mk (d.app (op ⦋0⦌) z) ∈ capClasses hb)
    (hmem : ∀ ρ : basedHalf c 0 X x _ (bandSub_le_north c 1) ⟶
        pullback (boundaryReading (Y := Values.reverse 1 (bottomPlane (basedSolid c X x))) τW
          (reverse_outer_vertices hτW)) (reverseBoundaryMap (basedSolid c X x)),
      ρ ≫ pullback.fst _ _ = restrictToBand c 0 X x _ _ →
      ρ ≫ pullback.snd _ _ ≫ faceEval squareFace squareFace_mem = upperValue c 0 X x ≫
        (eqToHom (congrArg Sigma.fst (basedPlane_pointed_succ c X x))).app _ ≫
          loopSquare _ (basedSolidPoint c X x) →
      ∀ (hb : IsPlane (Values.reverse 1 (bottomPlane (basedSolid c X x)))) z,
        SSet.π₀.mk ((ρ ≫ pullback.snd _ _).app (op ⦋0⦌) z) ∈ capClasses hb)
    {e : basedBand c 0 X x ⟶ basedMaps cornerBase_le_boundary
      (basedPlane c (reversedTruncation X) (truncationBase X x))
      (basedPoint c (reversedTruncation X) (truncationBase X x))}
    (he : Canon.IsWeakEquivalence e)
    (hg : Canon.IsHomotopic
      (boundaryReading (Y := Values.reverse 1 (bottomPlane (basedSolid c X x))) τW
          (reverse_outer_vertices hτW) ≫
        mapSpace.postcomp _ (bottomPlaneReverseIso c X x).hom) (e ≫ pullback.fst _ _))
    (hup : Canon.IsWeakEquivalence (restrictToBand c 0 X x _ (bandSub_le_north c 1) ≫ e ≫
      basedFaceEval _ _ cornerBase_le_boundary _ leftEdge_mem_boundary)) :
    Canon.IsWeakEquivalence ((capPairs (sphereBoundary c 0 X x)
      (mapSpace.precomp (shapeMap cornerBoundary_le) _) (capClasses hY)).ι ≫
        pullback.fst _ _ ≫ restrictToHalf c 0 X x _ (bandSub_le_south c 1)) := by
  obtain ⟨hT', hf'⟩ := isTangleTarget_reversedTruncation hX hf
  obtain ⟨_, _, _, _⟩ := kanComplex_basedTheories c 0 X x hf
  have := fibration_restrictToBand c 0 X x hf _ (bandSub_le_south c 1)
  have := kanComplex_basedMaps_boundary (basedPoint c (reversedTruncation X) (truncationBase X x))
    (isPlane_basedPlane c (X := reversedTruncation X) (truncationBase X x) hf' hT'.isNFoldSegal
      (hT'.satisfiesCSS _ le_rfl)).fibrant
  exact isWeakEquivalence_capPairs_basedPlane_of_below (j := c) hX hf le_rfl
    x hY (sphereValue_base c 0 X x) (lowerValue_base c 0 X x) (upperValue_base c 0 X x)
    (lowerValue_band c 0 X x) (upperValue_band c 0 X x) (restrictToHalf_band c 0 X x)
    (isWeakEquivalence_pullback_lift_restrictToHalf c 0 X x hT hloc)
    (sphereValue_south c 0 X x) (sphereValue_north c 0 X x) hτW hlong hlow hmem
    (fun hY' ↦ isWeakEquivalence_capPairs_based hY' _
      (hT'.isAdjointable_basedPlane hf' (truncationBase X x))) he hg hup

end TangleGeneral.Values
