import Canon.TangleGeneral.DimensionOne.Proofs.Halves.Homotopic
import Canon.TangleGeneral.DimensionOne.Proofs.Halves.Zigzag.StraightEnd
import Canon.TangleGeneral.DimensionOne.Proofs.Halves.Zigzag.Straighten
import Canon.TangleGeneral.DimensionOne.Proofs.Origin
import Canon.TangleGeneral.Local.Proofs.Diagonal

/-!
# The zigzag is the boundary of a birth up to homotopy

After the straightening the stages run through the points of the paths of births with the same
marks and other turning vectors.  Blending these along a further edge gives a second homotopy of
maps of the boundary into the curves with extrema, from the end of the straightening to the
attaching map of the births.  So restriction along the zigzag is homotopic to restriction along
that attaching map.

## Main definitions

* `TangleGeneral.DimensionOne.blendFamily`: the natural families of the blend.
* `TangleGeneral.DimensionOne.blending`: the homotopy of maps of the boundary.

## Main results

* `TangleGeneral.DimensionOne.blending_start`, `blending_end`: its two ends.
* `TangleGeneral.DimensionOne.isHomotopic_zigzag_birth`: **restriction along the zigzag is
  restriction along the attaching map of the births, up to homotopy.**
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherBord HigherTangle HigherCat
open Canon (mapSpace)
open TangleGeneral.Generation
open TangleGeneral.Local (Sub)
open TangleGeneral.Local.DiagonalCylinder (finish)

noncomputable section

namespace TangleGeneral.DimensionOne

variable {k : ℕ} {S : SSet.{0}} (ι : S ⟶ signedTurnSet 0 k) (hι : BirthPath.HasSmoothStarts ι)
  {L : SimplexCategoryᵒᵖ}

/-- The straightened stages at the times along an edge. -/
def straightenedData (z : (S ⊗ Δ[1]).obj L) : StageData k L.unop.len :=
  straightData ι hι (z, SSet.stdSimplex.objEquiv.symm (SimplexCategory.const L.unop ⦋1⦌ 1))

/-- They are straightened. -/
theorem straight_straightenedData (z : (S ⊗ Δ[1]).obj L) (s : ExtSimplex L.unop.len) :
    (straightenedData ι hι z).straight s.1 = 1 := by
  show edgeTime L.unop _ s.1 = 1
  simp [edgeTime_const]

/-- They are placed in the intervals of the paths of births. -/
theorem isPlaced_straightenedData (z : (S ⊗ Δ[1]).obj L) :
    ((straightenedData ι hι z).curve (BirthPath.intervals k L.unop.len)).IsPlaced :=
  (straightenedData ι hι z).intervals_of_straight_eq_one (straight_straightenedData ι hι z) ▸
    (straightenedData ι hι z).isPlaced_intervals

/-- The time of the blend along an edge. -/
def blendTime (v : (Δ[1] : SSet.{0}).obj L) : C(ExtSimplex L.unop.len, ℝ) :=
  ⟨fun s ↦ edgeTime L.unop (SSet.stdSimplex.objEquiv v) s.1,
    (contDiff_edgeTime _ _).continuous.comp continuous_subtype_val⟩

/-- **The families of the blend.** -/
def blendFamily : CellFamily k ((S ⊗ Δ[1]) ⊗ Δ[1]) where
  member z := (straightenedData ι hι z.1).straightBlend (straight_straightenedData ι hι z.1)
    (blendTime z.2) (isPlaced_straightenedData ι hι z.1)
  member_map {L L'} f z := by
    have e : (fun i ↦ (BirthPath.intervals k L.unop.len i).spatial f.unop.toOrderHom) =
        BirthPath.intervals k L'.unop.len := rfl
    exact ((straightenedData ι hι z.1).straightBlend_spatial
      (straight_straightenedData ι hι z.1) (blendTime z.2)
      (straightenedData ι hι ((S ⊗ Δ[1]).map f z.1)) f.unop.toOrderHom
      (straight_straightenedData ι hι _) (blendTime ((Δ[1] : SSet.{0}).map f z.2))
      (isPlaced_straightenedData ι hι z.1) (isPlaced_straightenedData ι hι _)
      (fun s ↦ congrArg (fun b : C(ExtSimplex L'.unop.len, Turn 0 k × Bool) ↦ b s)
        (NatTrans.naturality_apply ι f z.1.1))
      (fun s ↦ edgeTime_comp f.unop _ s) (fun s ↦ edgeTime_comp f.unop _ s))

variable {K : (Fin (k + 1) → SimplexCategory)ᵒᵖ} {g : K.unop ⟶ cellIndex (k + 1) (k + 1)}
  {w : (Δ[1] : SSet.{0}).obj L}

/-- **On the boundary relative to the ends the blend has only extrema.** -/
theorem mem_maximaCurves_blendFamily
    (hz : (relBoundary (cellIndex (k + 1) (k + 1)) (SSet.boundary 1)).Mem (K := K) (l := L)
      (ULift.up g, w)) (u : S.obj L) (v : (Δ[1] : SSet.{0}).obj L) :
    (maximaCurves k).Mem
      (((blendFamily ι hι).cellMap.app K).app L (ULift.up g, ((u, w), v))) := by
  let D := straightenedData ι hι (u, w)
  have hW := straight_straightenedData ι hι (u, w)
  have hp := isPlaced_straightenedData ι hι (u, w)
  have hI : (D.curve fun i ↦
      (BirthPath.intervals k L.unop.len i).reindex (g i).toOrderHom).IsPlaced :=
    OpenCurve.IsPlaced.reindex (D.curve (BirthPath.intervals k L.unop.len)) _ hp
  show ((D.straightBlend hW (blendTime v) hp).reindex fun i ↦ (g i).toOrderHom).HasPoints
    extremumPoint
  rw [D.straightBlend_reindex hW _ _ hp hI, D.hasPoints_straightBlend_iff hW]
  have h : ((D.marked D.isPlaced_intervals).reindex fun i ↦ (g i).toOrderHom).HasPoints
      extremumPoint := mem_maximaCurves_straightFamily ι hι hz u _
  rwa [D.marked_congr (D.intervals_of_straight_eq_one hW) _ hp, D.marked_reindex _ _ hI] at h

/-- **The blend**, a homotopy of maps of the boundary into the curves with extrema. -/
def blending :
    ((relBoundary (cellIndex (k + 1) (k + 1)) (SSet.boundary 1)).toDiagram ⋙ tensorRight S) ⋙
      tensorRight (Δ[1] : SSet.{0}) ⟶ (maximaCurves k).toDiagram :=
  Sub.lift (straightDomain k S ≫ (blendFamily ι hι).cellMap) _ fun z ↦
    mem_maximaCurves_blendFamily ι hι (g := ULift.down z.1.1.1.1) (w := z.1.1.1.2) z.1.1.2
      z.1.2 z.2

/-- An end of the cylinder at a simplex. -/
theorem ι₀_app_eq {X : SSet.{0}} (y : X.obj L) :
    (SSet.ι₀.app L y : (X ⊗ Δ[1] : SSet.{0}).obj L) =
      (y, SSet.stdSimplex.objEquiv.symm (SimplexCategory.const L.unop ⦋1⦌ 0)) :=
  Prod.ext rfl (SSet.stdSimplex.ext _ _ fun i ↦ by
    induction L using Opposite.rec with
    | op n =>
      induction n using SimplexCategory.rec with
      | _ d => exact SSet.ι₀_app_snd_apply y i)

/-- The other end of the cylinder at a simplex. -/
theorem ι₁_app_eq {X : SSet.{0}} (y : X.obj L) :
    (SSet.ι₁.app L y : (X ⊗ Δ[1] : SSet.{0}).obj L) =
      (y, SSet.stdSimplex.objEquiv.symm (SimplexCategory.const L.unop ⦋1⦌ 1)) :=
  Prod.ext rfl (SSet.stdSimplex.ext _ _ fun i ↦ by
    induction L using Opposite.rec with
    | op n =>
      induction n using SimplexCategory.rec with
      | _ d => exact SSet.ι₁_app_snd_apply y i)

/-- **The blend starts at the end of the straightening.** -/
theorem blending_start (j : (Fin (k + 1) → SimplexCategory)ᵒᵖ) :
    SSet.ι₀ ≫ (blending ι hι).app j = (finish _ ≫ straightening ι hι).app j := by
  ext L y
  refine Subtype.ext ?_
  change ((straightDomain k S ≫ (blendFamily ι hι).cellMap).app j).app L (SSet.ι₀.app L y) =
    ((straightDomain k S ≫ (straightFamily ι hι).cellMap).app j).app L (SSet.ι₁.app L y)
  rw [ι₀_app_eq, ι₁_app_eq]
  let D := straightenedData ι hι (y.2, y.1.1.2)
  have hW := straight_straightenedData ι hι (y.2, y.1.1.2)
  have hp := isPlaced_straightenedData ι hι (y.2, y.1.1.2)
  refine congrArg (fun σ : MarkedSimplex (cellLengths k) L.unop.len ↦
    σ.reindex fun i ↦ ((ULift.down y.1.1.1) i).toOrderHom) ?_
  show D.straightBlend hW _ hp = D.marked D.isPlaced_intervals
  rw [D.straightBlend_of_nonpos hW _ (fun s ↦ le_of_eq ?_) hp]
  · exact D.marked_congr (D.intervals_of_straight_eq_one hW).symm _ _
  · show edgeTime L.unop (SSet.stdSimplex.objEquiv.{0} (SSet.stdSimplex.objEquiv.{0}.symm
      (SimplexCategory.const L.unop ⦋1⦌ 0))) s.1 = 0
    rw [Equiv.apply_symm_apply, edgeTime_const]
    norm_num

/-- **The blend ends at the paths of births.** -/
theorem blending_end (j : (Fin (k + 1) → SimplexCategory)ᵒᵖ)
    (y : (((relBoundary (cellIndex (k + 1) (k + 1)) (SSet.boundary 1)).toDiagram ⋙
      tensorRight S).obj j).obj L) :
    (((blending ι hι).app j).app L (SSet.ι₁.app L y)).1 =
      ((BirthPath.pathMap ι hι).app j).app L (y.1.1.1, (y.2, y.1.1.2)) := by
  change ((straightDomain k S ≫ (blendFamily ι hι).cellMap).app j).app L (SSet.ι₁.app L y) = _
  rw [ι₁_app_eq]
  let D := straightenedData ι hι (y.2, y.1.1.2)
  have hW := straight_straightenedData ι hι (y.2, y.1.1.2)
  have hp := isPlaced_straightenedData ι hι (y.2, y.1.1.2)
  refine congrArg (fun σ : MarkedSimplex (cellLengths k) L.unop.len ↦
    σ.reindex fun i ↦ ((ULift.down y.1.1.1) i).toOrderHom) ?_
  show D.straightBlend hW _ hp = D.toData.family
  refine D.straightBlend_of_one_le hW _ (fun s ↦ ge_of_eq ?_) hp D.toData.isPlaced
  show edgeTime L.unop (SSet.stdSimplex.objEquiv.{0} (SSet.stdSimplex.objEquiv.{0}.symm
    (SimplexCategory.const L.unop ⦋1⦌ 1))) s.1 = 1
  rw [Equiv.apply_symm_apply, edgeTime_const]
  norm_num

variable (k) in
/-- **Restriction along the zigzag on the boundary is restriction along the attaching map of the
births, up to homotopy.** -/
theorem isHomotopic_zigzag_birth (Z : Local.Diagram (k + 1)) :
    Canon.IsHomotopic
      (mapSpace.precomp (Functor.whiskerRight (boundaryToShape k) (tensorRight (signedTurns k)) ≫
        zigzagShape (smoothSignedTurnSet 0 k).ι
          (BirthPath.hasSmoothStarts_smoothSignedTurnSet k)) Z)
      (mapSpace.precomp (birthAttaching k) Z) := by
  have h₁ := isHomotopic_precomp_of_homotopy (.refl _)
    (straightening (smoothSignedTurnSet 0 k).ι (BirthPath.hasSmoothStarts_smoothSignedTurnSet k))
    (straightening_start _ _) (g := finish _ ≫ straightening _ _) (fun _ ↦ rfl) (Z := Z)
  refine isHomotopic_precomp_of_homotopy h₁
    (blending (smoothSignedTurnSet 0 k).ι (BirthPath.hasSmoothStarts_smoothSignedTurnSet k))
    (blending_start _ _) fun j ↦ ?_
  ext L y
  exact Subtype.ext (blending_end _ _ j y)

end TangleGeneral.DimensionOne
