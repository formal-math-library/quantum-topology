import Canon.TangleGeneral.DimensionOne.Proofs.BaseValues.AlignedComponents
import Canon.TangleGeneral.Values.Proofs.Pointed.AlignedFibre

/-!
# Universal capped configurations at an aligned label are endomorphisms

At an aligned label the configurations of two points are, up to equivalence, the based maps out of
the boundary of the corner, and a cap on their boundary is a based square.  So the configurations
with a universal cap are the endomorphisms, by the value at either point.

## Main definitions

* `TangleGeneral.DimensionOne.boundaryLeftEnd`, `boundaryRightEnd`: a short edge of based
  boundary data, as an endomorphism.
* `TangleGeneral.DimensionOne.universalBasedClasses`: the components of based universal caps.

## Main results

* `TangleGeneral.DimensionOne.isWeakEquivalence_alignedCaps_left`,
  `isWeakEquivalence_alignedCaps_right`
-/

open CategoryTheory Simplicial Opposite Limits HigherCat HomotopicalAlgebra
open SSet.modelCategoryQuillen
open CobordismLow (Local.pairIndex Local.pairCorner Local.cornerBoundary Local.cornerBoundary_le)
open CobordismLow.DimensionTwo (DualPart.cellIndex)
open TangleGeneral.Values
open Canon (mapSpace componentsSubcomplex componentsLift)

noncomputable section

namespace TangleGeneral.DimensionOne

variable {j : ℕ} {C : Local.Diagram (j + 2)} (hC : IsTangleTarget (j + 1) C)
  (x : NUpleSimplicialSpace.Obj C)

/-- The based maps out of the boundary of the corner into the based plane. -/
abbrev boundaryData : SSet.{0} :=
  basedMaps cornerBase_le_boundary (targetPlane C x) (targetPoint C x)

/-- The left sides lie in the boundary. -/
theorem cornerLeft_le_boundary : CobordismLow.Local.cornerLeft ≤ Local.cornerBoundary :=
  CobordismLow.Local.cornerLeft_le.trans CobordismLow.Local.cornerSides_le

/-- The right sides lie in the boundary. -/
theorem cornerRight_le_boundary : cornerRight ≤ Local.cornerBoundary :=
  inf_le_left.trans CobordismLow.Local.cornerSides_le

/-- The left short edge of boundary data, as an endomorphism. -/
def boundaryLeftEnd : boundaryData x ⟶ kEnd (j + 1) C x :=
  basedFaceEval (targetPlane C x) (targetPoint C x) cornerBase_le_boundary _
      (cornerLeft_le_boundary topEdge_mem_cornerLeft) ≫
    basedEdgeToEnd j _ faceTrace_mem_iff_left C x

/-- The right short edge of boundary data, as an endomorphism. -/
def boundaryRightEnd : boundaryData x ⟶ kEnd (j + 1) C x :=
  basedFaceEval (targetPlane C x) (targetPoint C x) cornerBase_le_boundary _
      (cornerRight_le_boundary topEdge_mem_cornerRight) ≫
    basedEdgeToEnd j _ faceTrace_mem_iff_right C x

/-- The components of the based maps out of the corner that are universal caps. -/
abbrev universalBasedClasses : Set (SSet.π₀
    (basedMaps (cornerBase_le_boundary.trans Local.cornerBoundary_le) (targetPlane C x)
      (targetPoint C x))) :=
  SSet.mapπ₀ (pullback.fst _ _) ⁻¹' capClasses (isPlane_targetPlane x hC)

/-- Restrictions of fibres over a point to the chosen components are weak equivalences when the
restriction of the fibre of the chosen components is one. -/
theorem isWeakEquivalence_components_pullback_map {X Z Z₁ Z₂ X₁ X₂ : SSet.{0}} {f : X ⟶ Z}
    {c : Δ[0] ⟶ Z}
    {f₁ : X₁ ⟶ Z₁} {c₁ : Δ[0] ⟶ Z₁} {f₂ : X₂ ⟶ Z₂} {c₂ : Δ[0] ⟶ Z₂}
    {S : Set (SSet.π₀ X)} {m₁ : pullback f c ⟶ pullback f₁ c₁}
    {m₂ : pullback f₁ c₁ ⟶ pullback f₂ c₂}
    {m : pullback ((componentsSubcomplex X S).ι ≫ f) c ⟶ pullback f₂ c₂} {u₁ : X ⟶ X₁}
    {u₂ : X₁ ⟶ X₂} {u : (componentsSubcomplex X S : SSet.{0}) ⟶ X₂}
    (h₁ : m₁ ≫ pullback.fst _ _ = pullback.fst _ _ ≫ u₁)
    (h₂ : m₂ ≫ pullback.fst _ _ = pullback.fst _ _ ≫ u₂)
    (hm : m ≫ pullback.fst _ _ = pullback.fst _ _ ≫ u)
    (hu : (componentsSubcomplex X S).ι ≫ u₁ ≫ u₂ = u) (hw : Canon.IsWeakEquivalence m) :
    Canon.IsWeakEquivalence
      ((componentsSubcomplex _ (SSet.mapπ₀ (pullback.fst f c) ⁻¹' S)).ι ≫ m₁ ≫ m₂) := by
  have sq := (isPullback_componentsLift (pullback.fst f c) S).paste_vert
    (IsPullback.of_hasPullback f c)
  refine (congrArg Canon.IsWeakEquivalence ?_).mp
    ((Canon.IsWeakEquivalence.of_isIso sq.isoPullback.hom).comp hw)
  refine pullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  rw [Category.assoc, hm, ← hu, reassoc_of% sq.isoPullback_hom_fst,
    Canon.componentsLift_ι_assoc]
  simp only [Category.assoc, h₂, reassoc_of% h₁]

/-- A short edge of based universal caps, read on their boundary, is a weak equivalence when it is
one on based universal caps. -/
theorem isWeakEquivalence_universalBased_edge (f : op Local.pairIndex ⟶ op (DualPart.cellIndex 1 0))
    (hf : labelledFace f ∈ Local.cornerBoundary)
    (h : Canon.IsWeakEquivalence (basedClassFace (targetPlane C x) (targetPoint C x)
      cornerBase_le_pairCorner (capClasses (isPlane_targetPlane x hC)) f
      (Local.cornerBoundary_le hf))) :
    Canon.IsWeakEquivalence ((componentsSubcomplex _ (universalBasedClasses hC x)).ι ≫
      basedShrink _ _ cornerBase_le_boundary Local.cornerBoundary_le ≫
        basedFaceEval (targetPlane C x) (targetPoint C x) cornerBase_le_boundary f hf) :=
  isWeakEquivalence_components_pullback_map (pullback.lift_fst _ _ _) (pullback.lift_fst _ _ _)
    (pullback.lift_fst _ _ _)
    (congrArg (_ ≫ ·) (Canon.mapSpace.precomp_comp _ _ _).symm) h

variable {Y : SSet.{0}} [SSet.KanComplex Y] (e : Y ⟶ boundaryData x)

/-- Configurations with a cap on their boundary, as based maps out of the corner. -/
abbrev toBasedCorner :
    pullback (e ≫ basedShapeTrace (targetPlane C x) (targetPoint C x) cornerBase_le_boundary
      squareFace squareFace_mem)
      (basedFaceBoundary (targetPlane C x) (targetPoint C x) cornerBase_le_boundary squareFace
        squareFace_mem) ⟶
      basedMaps (cornerBase_le_boundary.trans Local.cornerBoundary_le) (targetPlane C x)
        (targetPoint C x) :=
  (isPullback_squareFace (targetPlane C x) (targetPoint C x)).lift (pullback.fst _ _ ≫ e)
    (pullback.snd _ _) ((Category.assoc _ _ _).trans pullback.condition)

variable (he : Canon.IsWeakEquivalence e)

include he in
/-- A short edge of configurations with a universal cap is a weak equivalence. -/
theorem isWeakEquivalence_alignedCaps_edge (v : boundaryData x ⟶ kEnd (j + 1) C x)
    (h : Canon.IsWeakEquivalence ((componentsSubcomplex _ (universalBasedClasses hC x)).ι ≫
      basedShrink _ _ cornerBase_le_boundary Local.cornerBoundary_le ≫ v)) :
    Canon.IsWeakEquivalence ((componentsSubcomplex _
      (SSet.mapπ₀ (toBasedCorner x e) ⁻¹' universalBasedClasses hC x)).ι ≫
        pullback.fst _ _ ≫ e ≫ v) :=
  have hY := (isPlane_targetPlane x hC).fibrant
  have := fibration_basedFaceBoundary (targetPlane C x) (targetPoint C x) cornerBase_le_boundary
    squareFace squareFace_mem hY
  have := Canon.mapSpace.fibration_precomp (shapeMap cornerBase_le_boundary) hY
  have : SSet.KanComplex (boundaryData x) :=
    have := Canon.fibration_pullback_snd (mapSpace.precomp (shapeMap cornerBase_le_boundary)
      (targetPlane C x))
      (SSet.const (constVertex (shape cornerBase).toDiagram (targetPoint C x)) : Δ[0] ⟶ _)
    have : SSet.KanComplex (Δ[0] : SSet.{0}) := HigherCat.kanComplex_stdSimplex_zero
    isFibrant_of_fibration (pullback.snd (mapSpace.precomp (shapeMap cornerBase_le_boundary)
      (targetPlane C x))
    (SSet.const (constVertex (shape cornerBase).toDiagram (targetPoint C x)) : Δ[0] ⟶ _))
  isWeakEquivalence_components_of_isPullback he (isPullback_squareFace _ _) _ v h

include he in
/-- **Configurations at an aligned label with a universal cap are the endomorphisms by their first
point.** -/
theorem isWeakEquivalence_alignedCaps_left :
    Canon.IsWeakEquivalence ((componentsSubcomplex _
      (SSet.mapπ₀ (toBasedCorner x e) ⁻¹' universalBasedClasses hC x)).ι ≫
        pullback.fst _ _ ≫ e ≫ boundaryLeftEnd x) := by
  refine isWeakEquivalence_alignedCaps_edge hC x e he _ ?_
  have h := (isWeakEquivalence_universalBased_edge hC x _ (cornerLeft_le_boundary
    topEdge_mem_cornerLeft) (isWeakEquivalence_capLeftEdge_of_adjointable (isPlane_targetPlane x hC)
      (hC.replacement.isAdjointable_basedPlane
        (Canon.InjectiveReplacement.isInjectivelyFibrant fun K ↦ hC.kanComplex K.unop) _) _)).comp
    ((Bridge.isWeakEquivalence_iff _).2 (isWeakEquivalence_basedEdgeToEnd j _
      faceTrace_mem_iff_left x fun K ↦ hC.kanComplex K.unop))
  convert h using 1
  exact ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))).symm

include he in
/-- **Configurations at an aligned label with a universal cap are the endomorphisms by their second
point.** -/
theorem isWeakEquivalence_alignedCaps_right :
    Canon.IsWeakEquivalence ((componentsSubcomplex _
      (SSet.mapπ₀ (toBasedCorner x e) ⁻¹' universalBasedClasses hC x)).ι ≫
        pullback.fst _ _ ≫ e ≫ boundaryRightEnd x) := by
  refine isWeakEquivalence_alignedCaps_edge hC x e he _ ?_
  have h := (isWeakEquivalence_universalBased_edge hC x _ (cornerRight_le_boundary
    topEdge_mem_cornerRight) (isWeakEquivalence_capRightEdge_of_adjointable
      (isPlane_targetPlane x hC) (hC.replacement.isAdjointable_basedPlane
        (Canon.InjectiveReplacement.isInjectivelyFibrant fun K ↦ hC.kanComplex K.unop) _) _)).comp
    ((Bridge.isWeakEquivalence_iff _).2 (isWeakEquivalence_basedEdgeToEnd j _
      faceTrace_mem_iff_right x fun K ↦ hC.kanComplex K.unop))
  convert h using 1
  exact ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))).symm

end TangleGeneral.DimensionOne
