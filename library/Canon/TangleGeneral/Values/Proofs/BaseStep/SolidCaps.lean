import Canon.TangleGeneral.Values.Proofs.BaseStep.UpperPairs
import Canon.TangleGeneral.Values.Proofs.Pointed.Plane

/-!
# The base of the caps of a solid from those of its bottom plane

The two halves of a boundary sphere are edges of the based fibre of a solid over their band.  When
the lower halves are pairs of a band and a universal cap of the bottom plane, and the upper halves
those of the bottom plane read backwards, with the squares of the edges as the squares of the caps
and the same triangle of the band on top, then the value at the lower half is a weak equivalence
on the pairs of a boundary and a universal cap of the based fibre.

## Main results

* `TangleGeneral.Values.IsSolid.isWeakEquivalence_capPairs`
-/

open CategoryTheory Simplicial Opposite Limits HigherCat HomotopicalAlgebra
  SSet.modelCategoryQuillen
open CobordismLow.Local (capPairs pairCorner cornerBoundary cornerBoundary_le cornerSides_le
  cornerLeft)
open CobordismLow.DimensionTwo (DualPart.cellIndex)
open Canon (mapSpace componentsLift)

noncomputable section

namespace TangleGeneral.Values

variable {X : Local.Diagram 3} {p : NUpleSimplicialSpace.Obj X}

/-- The based fibre of a solid is a plane. -/
theorem IsSolid.isPlane_loopFibre (hX : IsSolid X) (p : NUpleSimplicialSpace.Obj X) :
    IsPlane (loopFibre X p) :=
  isPlane_basedPlane 1 p hX.fibrant hX.segal (hX.complete 1)

/-- The edges of the based fibre of a solid with adjoints are adjointable. -/
theorem IsSolid.isAdjointable_loopFibre (hX : IsSolid X) (hA : AdmitsAdjoints 2 X)
    (p : NUpleSimplicialSpace.Obj X)
    (f : Bridge.levelPoint (NUpleSimplicialSpace.cells 1 (loopFibre X p)) 1) :
    CobordismLow.DimensionTwo.DualPart.IsAdjointable
      (NUpleSimplicialSpace.cells 1 (loopFibre X p)) f :=
  isAdjointable_basedPlane 1 p hX.fibrant hX.segal (hX.complete 1)
    (fun g ↦ hX.isAdjointable_edgePlane hA g) f

variable {N MU MV MW K : SSet.{0}} [SSet.KanComplex N] [SSet.KanComplex MU] [SSet.KanComplex MV]
  [SSet.KanComplex MW]

/-- **The base of the caps of a solid.** -/
theorem IsSolid.isWeakEquivalence_capPairs (hX : IsSolid X) (hA : AdmitsAdjoints 2 X)
    (g : N ⟶ mapSpace (shape cornerBoundary).toDiagram (loopFibre X p))
    {u : MU ⟶ MW} [Fibration u] {s : MV ⟶ MW}
    {eL : MU ⟶ (loopFibre X p).obj (op (DualPart.cellIndex 1 0))}
    {eR : MV ⟶ (loopFibre X p).obj (op (DualPart.cellIndex 1 0))}
    {eW : MW ⟶ (loopFibre X p).obj (op (DualPart.cellIndex 0 0))}
    {y : NUpleSimplicialSpace.Obj (loopFibre X p)}
    (hL : eL ≫ (loopFibre X p).map (edgeEnd 0) = SSet.const (objPoint y _))
    (hR : eR ≫ (loopFibre X p).map (edgeEnd 1) = SSet.const (objPoint y _))
    (hu : eL ≫ (loopFibre X p).map (edgeEnd 1) = u ≫ eW)
    (hs : eR ≫ (loopFibre X p).map (edgeEnd 0) = s ≫ eW)
    {ψ : N ⟶ pullback u s} (hψ : Canon.IsWeakEquivalence ψ)
    (hhom : Canon.IsHomotopic (g ≫ mapSpace.precomp (shapeMap cornerSides_le) _)
      (ψ ≫ sidesReading hL hR hu hs pullback.condition))
    {gL : MW ⟶ mapSpace (shape cornerBoundary).toDiagram (bottomPlane X)}
    (ρL : MU ⟶ pullback gL (mapSpace.precomp (shapeMap cornerBoundary_le) (bottomPlane X)))
    (hρL₁ : ρL ≫ pullback.fst _ _ = u)
    (hρL₂ : ∀ z, SSet.π₀.mk ((ρL ≫ pullback.snd _ _).app (op ⦋0⦌) z) ∈
      capClasses hX.isPlane_bottomPlane)
    (hsqL : ρL ≫ pullback.snd _ _ ≫ capBoxEval (bottomPlane X) =
      lowerReading eL hL ≫
        shortSquareMap (loopSub X p).ι 1 2 (by decide) topEdge_mem_cornerLeft)
    {gU : MW ⟶ mapSpace (shape cornerBoundary).toDiagram (Values.reverse 1 (bottomPlane X))}
    (ρU : MV ⟶ pullback gU (reverseBoundaryMap X))
    (hρU₁ : ρU ≫ pullback.fst _ _ = s)
    {hρU₂ : ∀ z, SSet.π₀.mk (ρU.app (op ⦋0⦌) z) ∈
      SSet.mapπ₀ (pullback.snd gU (reverseBoundaryMap X)) ⁻¹'
        capClasses hX.isPlane_bottomPlane.reverse_snd}
    (hρU : Canon.IsWeakEquivalence (componentsLift
      (SSet.mapπ₀ (pullback.snd gU (reverseBoundaryMap X)) ⁻¹'
        capClasses hX.isPlane_bottomPlane.reverse_snd) ρU hρU₂))
    (hsqU : ρU ≫ pullback.snd _ _ ≫ faceEval squareFace squareFace_mem =
      eR ≫ loopSquare X p)
    (hw : gU ≫ boundarySides (Values.reverse 1 (bottomPlane X)) =
      bandReading y eW ≫ endsToSides X p)
    (htop : ∀ o, upperTop gU o = boundaryTop (gL.app (op ⦋0⦌) o))
    {evL : MU ⟶ K} (hevL : Canon.IsWeakEquivalence evL) {ev : N ⟶ K}
    (hev : Canon.IsHomotopic ev (ψ ≫ pullback.fst u s ≫ evL)) :
    Canon.IsWeakEquivalence
      ((capPairs g (mapSpace.precomp (shapeMap cornerBoundary_le) (loopFibre X p))
        (capClasses (hX.isPlane_loopFibre p))).ι ≫ pullback.fst _ _ ≫ ev) := by
  have hY := hX.isPlane_loopFibre p
  obtain ⟨r, hr, hsq, hρ⟩ := exists_upperHalves_of_pairs hX hw ρU hρU₁ hρU
  have er : r = upperReading eR hR := by
    refine (isPullback_endsToSides X p).hom_ext ?_ ?_
    · rw [hr, upperReading_band hs]
    · rw [hsq, hsqU, reassoc_of% upperReading_faceEval]
  subst er
  refine isWeakEquivalence_capPairs_of_plane hY
    (isWeakEquivalence_capClasses_left hY (hX.isAdjointable_loopFibre hA p)) g (a := 𝟙 N)
    (.of_isIso _) (c := ψ ≫ sidesReading hL hR hu hs pullback.condition)
    (by rwa [Category.id_comp]) hψ (lowerReading_band (hL := hL) hu) hr ?_ ?_
    (fun z ↦ lowerReading_mem hY (hX.isAdjointable_loopFibre hA p) z) _ hρ
    (mk_mem_upperClasses hY (lowerReading_band (hL := hL) hu) hA fun z ↦ ?_) hevL
    (by rwa [Category.id_comp])
  · rw [Category.assoc, sidesReading_left]
  · rw [Category.assoc, sidesReading_right]
  · obtain ⟨z', hz', b, hb, hbox, htop'⟩ :=
      exists_isUniversalCap_of_pairs hX gL ρL hρL₁ hρL₂ hsqL z
    exact ⟨z', hz', b, hb, hbox, htop'.trans (htop _).symm⟩

end TangleGeneral.Values

end
