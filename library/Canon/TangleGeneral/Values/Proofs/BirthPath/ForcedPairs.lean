import Canon.TangleGeneral.Values.Proofs.AlignedImage
import Canon.TangleGeneral.Values.Proofs.BirthPath.MirroredUnit
import Canon.TangleGeneral.Values.Proofs.BirthPath.UnitData

/-!
# Two pairs of fillers force units

At an aligned turn the two signs put one minimum next to a maximum on either side.  A pair of
fillers for each sign gives a configuration and a mirrored configuration over the two old data.
When these are zigzags with one corner, both old data carry a unit, and so both spaces of pairs of
fillers are contractible.

## Main definitions

* `TangleGeneral.Values.shiftedCornerOld`: the corner in the mirrored old data.

## Main results

* `TangleGeneral.Values.exists_mirrorRegion_of_pair`: mirrored configurations from pairs.
* `TangleGeneral.Values.mk_mem_unitClasses_of_pairs`: **two pairs force units.**
* `TangleGeneral.Values.isWeakEquivalence_toUnit_pairs_fibres_of_pairs`: **one pair for each sign
  makes both fibres contractible.**
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HomotopicalAlgebra HigherCat
open HigherCat.Bridge
open SSet.modelCategoryQuillen
open CartesianMonoidalCategory (toUnit)
open CobordismLow.Local (hullBoundary pairRegion pairOld pairCorner pairOld_le_long pairLong_le
  avoiding longVertices)
open CobordismLow.DimensionTwo.DualPart (IsAdjointable)
open CobordismGeneral.Generation (cubeBox cubeIndex cubeOld cubeRegion cubeFaces cubeWith
  cubeWith_le cubeFaces_le_cubeWith cubeOld_le cubeCell_le)
open CobordismGeneral.Values (mirrorRegion)
open TangleGeneral.Local (Diagram Sub)
open TangleGeneral.Generation (relBoundary)
open Canon (mapSpace IsInjectivelyFibrant)

noncomputable section

namespace TangleGeneral.Values

/-- The shifted corner lies in the mirrored old data. -/
theorem labelledFace_shiftVertices_comp_mem_mirrorOld
    {J : (Fin 2 → SimplexCategory)ᵒᵖ} (f : op CobordismLow.Local.pairIndex ⟶ J)
    (h : labelledFace f ∈ pairCorner) :
    labelledFace (CobordismGeneral.Values.shiftVertices.op ≫ f) ∈ reflectFaces 0 pairOld := by
  rw [reflectFaces_pairOld_eq_long]
  exact ⟨labelledFace_shiftVertices_comp_mem_mirrorLong f h, fun e ↦
    (by decide : (2 : Fin 3) ∉ ({0, 1} : Finset (Fin 3)))
      (h.1.2 (e.2.2 (by decide : (2 : Fin 3) ∈ ({0, 2} : Finset (Fin 3)))))⟩

/-- The corner inside the mirrored old data. -/
def shiftedCornerOld : (shape pairCorner).toDiagram ⟶ (shape (reflectFaces 0 pairOld)).toDiagram :=
  Local.Sub.lift ((shape pairCorner).ι ≫
      Canon.mapSpace.corepMap CobordismGeneral.Values.shiftVertices.op) _
    fun z ↦ labelledFace_shiftVertices_comp_mem_mirrorOld _ z.2

/-- The shifted corner factors through the mirrored old data. -/
theorem shiftedCornerOld_comp :
    shiftedCornerOld ≫ shapeMap reflectFaces_pairOld_le = shiftedCorner :=
  rfl

/-- The long box of the mirrored configuration over the cube. -/
def mirrorLongValue (j : ℕ) :
    HigherCat.representable.{0} (cubeIndex (j + 2)) ⟶
      (shape (cubeFaces j mirrorRegion)).toDiagram :=
  cellCorep (cubeIndex (j + 2)) ≫ faceBox (cubeBox j longVertices) cubeBox_mirrorLong.1 ≫
    shapeMap (cubeWith_le j mirrorRegion (reflectFaces 0 CobordismLow.Local.pairLong))

variable {j : ℕ} {Z : Diagram (j + 2)} {Q : SSet.{0}}
  {β : Q ⟶ mapSpace (HigherCat.representableBoundary (cubeIndex (j + 2))) Z}
  {φ : pullback β (mapSpace.precomp (HigherCat.representableBoundaryι (cubeIndex (j + 2))) Z) ⟶
    mapSpace (relBoundary (cubeIndex (j + 2)) (SSet.boundary 1)).toDiagram Z}
  (hf : IsInjectivelyFibrant Z) (hS : IsNFoldSegal Z) (hc : SatisfiesCSS Z (Fin.last (j + 1)))
  (v' : Q _⦋0⦌) {o' : (mapSpace (shape (cubeMirrorOld j)).toDiagram Z) _⦋0⦌}
  {u' : mirrorRegionOver o' ⟶ pullback
    (mapSpace.precomp (HigherCat.representableBoundaryι (cubeIndex (j + 2))) Z)
    (SSet.const (X := Δ[0]) (β.app _ v'))} (hu' : Canon.IsWeakEquivalence u')
  (e' : Fin 2) {c' : (mapSpace (relBoundary (cubeIndex (j + 2)) (endPart e')).toDiagram Z) _⦋0⦌}
  (hc₀' : (mapSpace.precomp (boundaryCorner j) Z).app _ ((mapSpace.precomp (faceBoxBoundary
    (cubeBox j longVertices) fun G hG ↦ (cubeBox_mirrorLong.2.1 G).2 hG) Z).app _ o') =
      (mapSpace.precomp (otherEndBoundary (cubeIndex (j + 2)) e') Z).app _ c')
  (hψ' : Canon.IsHomotopic
    (u' ≫ fillersAt (HigherCat.representableBoundaryι (cubeIndex (j + 2))) β v' ≫ φ)
    (mirrorRegionLong o' ≫ fillersMap (boundaryCorner_ι j) hc₀' ≫
      withFarEnd (isPushout_otherEnd (cubeIndex (j + 2)) e') c'))
  (hpair' : ∃ z, (pullback.fst φ
      (mapSpace.precomp (relBoundary (cubeIndex (j + 2)) (SSet.boundary 1)).ι Z) ≫
        pullback.fst β (mapSpace.precomp (HigherCat.representableBoundaryι (cubeIndex (j + 2))) Z)
      ).app (op ⦋0⦌) z = v')

include hf hu' hψ' hpair' in
/-- **Mirrored configurations from pairs of fillers.**  A pair of fillers over a configuration
gives, over its mirrored old data, a map out of the mirrored configuration whose long box is up to
a path the value at the far end. -/
theorem exists_mirrorRegion_of_pair :
    ∃ y : (mapSpace (shape (cubeFaces j mirrorRegion)).toDiagram Z) _⦋0⦌,
      (mapSpace.precomp (shapeMap (cubeWith_le j mirrorRegion (reflectFaces 0 pairOld))) Z).app _
          y = o' ∧
        SSet.π₀.mk ((mapSpace.precomp (mirrorLongValue j) Z).app _ y) =
          SSet.π₀.mk ((mapSpace.precomp (farCell (cubeIndex (j + 2)) e') Z).app _ c') := by
  obtain ⟨y, d, hd₁, hd₂⟩ := exists_reading_of_pair hf
    (isPushout_otherEnd (cubeIndex (j + 2)) e') v' hu'
    (read := mirrorRegionLong o' ≫ fillersMap (boundaryCorner_ι j) hc₀')
    (by rw [Category.assoc]; exact hψ') hpair'
  refine ⟨(pullback.fst (mapSpace.precomp
    (shapeMap (cubeWith_le j mirrorRegion (reflectFaces 0 pairOld))) Z)
      (SSet.const (X := Δ[0]) o')).app _ y, ?_, ?_⟩
  · rw [← NatTrans.comp_app_apply, pullback.condition, SSet.comp_const, SSet.const_app]
    exact map_const_self o'
  have hlong : (mirrorRegionLong o' ≫ fillersMap (boundaryCorner_ι j) hc₀') ≫ pullback.fst _ _ =
      pullback.fst _ _ ≫ mapSpace.precomp (mirrorLongValue j) Z := by
    rw [mirrorLongValue, Canon.mapSpace.precomp_comp]
    simp [mirrorRegionLong, pullback.map, pullback.lift_fst, pullback.lift_fst_assoc]
  rw [← NatTrans.comp_app_apply, ← hlong, ← hd₂, ← hd₁, otherEndCell_ι,
    ← NatTrans.comp_app_apply, ← Canon.mapSpace.precomp_comp, Local.Sub.homOfLE_ι, farCell_ι]
  exact mk_precomp_insertAt_eq d _ _

variable (v : Q _⦋0⦌) {o : (mapSpace (shape (cubeOld j)).toDiagram Z) _⦋0⦌}
  {u : regionOver o ⟶ pullback
    (mapSpace.precomp (HigherCat.representableBoundaryι (cubeIndex (j + 2))) Z)
    (SSet.const (X := Δ[0]) (β.app _ v))} (hu : Canon.IsWeakEquivalence u)
  (e : Fin 2) {c : (mapSpace (relBoundary (cubeIndex (j + 2)) (endPart e)).toDiagram Z) _⦋0⦌}
  (hc₀ : (mapSpace.precomp (boundaryCorner j) Z).app _ ((mapSpace.precomp (faceBoxBoundary
    (cubeBox j longVertices) fun G hG ↦ (cubeBox_long.2.1 G).2 hG) Z).app _ o) =
      (mapSpace.precomp (otherEndBoundary (cubeIndex (j + 2)) e) Z).app _ c)
  (hψ : Canon.IsHomotopic
    (u ≫ fillersAt (HigherCat.representableBoundaryι (cubeIndex (j + 2))) β v ≫ φ)
    (regionLong o ≫ fillersMap (boundaryCorner_ι j) hc₀ ≫
      withFarEnd (isPushout_otherEnd (cubeIndex (j + 2)) e) c))
  (hpair : ∃ z, (pullback.fst φ
      (mapSpace.precomp (relBoundary (cubeIndex (j + 2)) (SSet.boundary 1)).ι Z) ≫
        pullback.fst β (mapSpace.precomp (HigherCat.representableBoundaryι (cubeIndex (j + 2))) Z)
      ).app (op ⦋0⦌) z = v)
  (hadj : ∀ q : levelPoint (NUpleSimplicialSpace.cells 1 (plane j Z)) 1,
    IsAdjointable (NUpleSimplicialSpace.cells 1 (plane j Z)) q)
  (hzig : ∀ y : (mapSpace (shape (cubeRegion j)).toDiagram Z) _⦋0⦌,
    (mapSpace.precomp (shapeMap ((cubeOld_le j).trans (cubeCell_le j))) Z).app _ y = o →
    SSet.π₀.mk ((mapSpace.precomp (longValue j) Z).app _ y) =
        SSet.π₀.mk ((mapSpace.precomp (farCell (cubeIndex (j + 2)) e) Z).app _ c) →
    IsZigzag ((cubeReading j (s := pairRegion) (S := cubeRegion j) le_rfl Z).app _ y))
  (hzig' : ∀ y : (mapSpace (shape (cubeFaces j mirrorRegion)).toDiagram Z) _⦋0⦌,
    (mapSpace.precomp (shapeMap (cubeWith_le j mirrorRegion (reflectFaces 0 pairOld))) Z).app _
        y = o' →
    SSet.π₀.mk ((mapSpace.precomp (mirrorLongValue j) Z).app _ y) =
        SSet.π₀.mk ((mapSpace.precomp (farCell (cubeIndex (j + 2)) e') Z).app _ c') →
    IsMirroredZigzag ((cubeReading j (S := cubeFaces j mirrorRegion) le_rfl Z).app (op ⦋0⦌) y))
  (hcorner : SSet.π₀.mk ((mapSpace.precomp shiftedCornerOld (plane j Z)).app (op ⦋0⦌)
      ((cubeReading j (cubeFaces_le_cubeWith j reflectFaces_pairOld_le) Z).app _ o')) =
    SSet.π₀.mk ((toCorner (plane j Z)).app (op ⦋0⦌)
      ((cubeReading j (cubeFaces_pairOld_le j) Z).app _ o)))

include hf hS hc hu hψ hpair hu' hψ' hpair' hadj hzig hzig' hcorner in
/-- **Two pairs of fillers force units.**  Let a pair of fillers for either sign be given over two
configurations with old data and mirrored old data of one corner, such that the configurations
over them with the long box of the far values are zigzags.  Then both old data carry a unit. -/
theorem mk_mem_unitClasses_of_pairs :
    SSet.π₀.mk o ∈ cubeUnitClasses (isPlane_plane hf hS hc) ∧
      SSet.π₀.mk o' ∈ cubeMirrorClasses (isPlane_plane hf hS hc) := by
  obtain ⟨y, hy, hlong⟩ := exists_region_of_pair v hf hu e hc₀ hψ hpair
  obtain ⟨y', hy', hlong'⟩ := exists_mirrorRegion_of_pair hf v' hu' e' hc₀' hψ' hpair'
  let r := (cubeReading j (s := pairRegion) (S := cubeRegion j) le_rfl Z).app _ y
  let r' := (cubeReading j (S := cubeFaces j mirrorRegion) le_rfl Z).app (op ⦋0⦌) y'
  have hold : oldData r = (cubeReading j (cubeFaces_pairOld_le j) Z).app _ o := by
    rw [← hy, ← NatTrans.comp_app_apply, oldData, ← NatTrans.comp_app_apply,
      cubeReading_precomp (Z := Z) (S := cubeOld j) (T := cubeRegion j)
        (pairOld_le_long.trans pairLong_le) ((cubeOld_le j).trans (cubeCell_le j))
        (cubeFaces_pairOld_le j) (le_rfl : cubeFaces j pairRegion ≤ cubeRegion j)]
  have hold' : (mapSpace.precomp (shapeMap reflectFaces_pairOld_le) (plane j Z)).app _ r' =
      (cubeReading j (cubeFaces_le_cubeWith j reflectFaces_pairOld_le) Z).app _ o' := by
    have w := cubeReading_precomp (Z := Z) (s := reflectFaces 0 pairOld) (t := mirrorRegion)
      (S := cubeMirrorOld j) (T := cubeFaces j mirrorRegion) reflectFaces_pairOld_le
      (cubeWith_le j mirrorRegion (reflectFaces 0 pairOld))
      (cubeFaces_le_cubeWith j reflectFaces_pairOld_le) le_rfl
    rw [← hy', ← NatTrans.comp_app_apply (mapSpace.precomp
      (shapeMap (cubeWith_le j mirrorRegion (reflectFaces 0 pairOld))) Z), ← w,
      NatTrans.comp_app_apply]
  have hcor : SSet.π₀.mk ((mapSpace.precomp shiftedCorner (plane j Z)).app (op ⦋0⦌) r') =
      SSet.π₀.mk (regionCorner r) := by
    rw [← shiftedCornerOld_comp, Canon.mapSpace.precomp_comp, NatTrans.comp_app_apply, hold',
      hcorner]
    exact congrArg (fun w ↦ SSet.π₀.mk ((toCorner (plane j Z)).app (op ⦋0⦌) w)) hold.symm
  have h := forced_mem_cubeUnitClasses (isPlane_plane hf hS hc) hadj
    ((cubeOld_le j).trans (cubeCell_le j)) (hzig y hy hlong) (hzig' y' hy' hlong') hcor
  have h' := forced_mem_cubeMirrorClasses (isPlane_plane hf hS hc) hadj (hzig y hy hlong)
    (hzig' y' hy' hlong') hcor
  rw [Local.mk_mem_classesOver, hy] at h
  rw [Local.mk_mem_classesOver, hy'] at h'
  exact ⟨h, h'⟩

include hf hS hc hu hψ hpair hu' hψ' hpair' hadj hzig hzig' hcorner in
/-- **One pair of fillers for each sign makes both fibres contractible.** -/
theorem isWeakEquivalence_toUnit_pairs_fibres_of_pairs :
    HigherCat.IsWeakEquivalence (toUnit (pullback
      (pullback.fst φ (mapSpace.precomp (relBoundary (cubeIndex (j + 2)) (SSet.boundary 1)).ι Z) ≫
        pullback.fst β (mapSpace.precomp (HigherCat.representableBoundaryι (cubeIndex (j + 2))) Z))
      (SSet.const (X := Δ[0]) v))) ∧
    HigherCat.IsWeakEquivalence (toUnit (pullback
      (pullback.fst φ (mapSpace.precomp (relBoundary (cubeIndex (j + 2)) (SSet.boundary 1)).ι Z) ≫
        pullback.fst β (mapSpace.precomp (HigherCat.representableBoundaryι (cubeIndex (j + 2))) Z))
      (SSet.const (X := Δ[0]) v'))) :=
  have h := mk_mem_unitClasses_of_pairs hf hS hc v' hu' e' hc₀' hψ' hpair' v hu e hc₀ hψ hpair
    hadj hzig hzig' hcorner
  ⟨isWeakEquivalence_toUnit_pairs_fibre_of_edge hf hS hc v h.1 hu e hc₀ hψ,
    isWeakEquivalence_toUnit_pairs_fibre_of_mirroredEdge (o := o') hf hS hc v' h.2 hu' e' hc₀' hψ'⟩

end TangleGeneral.Values
