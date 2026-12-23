import Canon.TangleGeneral.Values.Proofs.BaseStep.SphereStep
import Canon.TangleGeneral.Values.Proofs.Hemispheres.BandTriangleHomotopy
import Canon.TangleGeneral.Values.Proofs.Hemispheres.BandUpperStrict
import Canon.TangleGeneral.Values.Proofs.Hemispheres.HalvesLocal

/-!
# The recursion of the caps along the triangle of the band

With the triangle of the band, excision for the two halves and the reading of the band in the
sphere of one dimension less, the invariant of the caps passes to the next dimension as soon as
the corners of the halves are universal caps, since the triangle of the band is homotopic to that
of the smaller sphere and the upper half reads as the lower half below.

## Main results

* `TangleGeneral.Values.SphereCaps.isWeakEquivalence_succ_bandTriangle`
-/

open CategoryTheory Simplicial Opposite Limits HigherCat
open HigherBord HigherTangle
open TangleGeneral.Labels TangleGeneral.Slices
open CobordismLow.Local (capPairs pairCorner cornerBoundary cornerBoundary_le)
open CobordismLow.DimensionTwo (DualPart.cellIndex)
open Canon (mapSpace)

noncomputable section

namespace TangleGeneral.Values

variable {c m : ℕ} {X : Local.Diagram (c + 1 + (m + 1) + 2)}

/-- **The invariant passes to the next dimension along the triangle of the band**, given the
membership of the corners of the halves. -/
theorem SphereCaps.isWeakEquivalence_succ_bandTriangle (hQ : SphereCaps c m)
    (hX : IsTangleTarget (c + 1) X) (hf : Canon.IsInjectivelyFibrant X) (hT : Local.IsTarget X)
    (hsmall : EvOriginEquivalence (c + 1) (m + 1)) (hbig : EvOriginEquivalence (c + 1) (m + 2))
    (x : NUpleSimplicialSpace.Obj X) (hY : IsPlane (basedPlane (c + 1 + (m + 1)) X x))
    (hlow : ∀ d : basedHalf c (m + 1) X x _ (bandSub_le_south c (m + 1 + 1)) ⟶
        mapSpace (shape pairCorner).toDiagram (bottomPlane (basedSolid (c + 1 + m) X x)),
      d ≫ mapSpace.precomp (shapeMap cornerBoundary_le) _ = restrictToBand c (m + 1) X x _ _ ≫
        boundaryReading (bandTriangle c m X x) (bandTriangle_base c m X x) →
      d ≫ faceEval squareFace squareFace_mem = lowerValue c (m + 1) X x ≫
        (eqToHom (congrArg Sigma.fst (basedPlane_pointed_succ (c + 1 + m) X x))).app _ ≫
          lowerSquare _ (basedSolidPoint (c + 1 + m) X x) →
      ∀ (hb : IsPlane (bottomPlane (basedSolid (c + 1 + m) X x))) z,
        SSet.π₀.mk (d.app (op ⦋0⦌) z) ∈ capClasses hb)
    (hmem : ∀ ρ : basedHalf c (m + 1) X x _ (bandSub_le_north c (m + 1 + 1)) ⟶
        pullback (boundaryReading
          (Y := Values.reverse 1 (bottomPlane (basedSolid (c + 1 + m) X x)))
          (bandTriangle c m X x) (reverse_outer_vertices (bandTriangle_base c m X x)))
          (reverseBoundaryMap (basedSolid (c + 1 + m) X x)),
      ρ ≫ pullback.fst _ _ = restrictToBand c (m + 1) X x _ _ →
      ρ ≫ pullback.snd _ _ ≫ faceEval squareFace squareFace_mem = upperValue c (m + 1) X x ≫
        (eqToHom (congrArg Sigma.fst (basedPlane_pointed_succ (c + 1 + m) X x))).app _ ≫
          loopSquare _ (basedSolidPoint (c + 1 + m) X x) →
      ∀ (hb : IsPlane (Values.reverse 1 (bottomPlane (basedSolid (c + 1 + m) X x)))) z,
        SSet.π₀.mk ((ρ ≫ pullback.snd _ _).app (op ⦋0⦌) z) ∈ capClasses hb) :
    Canon.IsWeakEquivalence ((capPairs (sphereBoundary c (m + 1) X x)
      (mapSpace.precomp (shapeMap cornerBoundary_le) _) (capClasses hY)).ι ≫
        pullback.fst _ _ ≫ restrictToHalf c (m + 1) X x _ (bandSub_le_south c (m + 1 + 1))) := by
  refine hQ.isWeakEquivalence_succ hX hf hT (isLocal_union_halfSub c (m + 1 + 1)) x hY
    (bandTriangle_base c m X x) (bandTriangle_long c m X x) hlow hmem
    (e := bandSphere c m X x ≫ sphereReverse c m
      ((NUpleSimplicialSpace.truncation (c + 1 + m + 2) 1).obj X) (truncationBase X x))
    (((Bridge.isWeakEquivalence_iff _).2 (isWeakEquivalence_bandSphere c m x hf hX hsmall
      hbig)).comp (Canon.IsWeakEquivalence.of_isIso _)) ?_ ?_
  · exact isHomotopic_bandTriangle_boundary c m X x
  · have := isWeakEquivalence_sphereReverse_restrictToHalf c m _ (truncationBase X x) _
      (bandSub_le_south c (m + 1)) ((congrArg Canon.IsWeakEquivalence (Category.assoc _ _ _)).mpr
        (isWeakEquivalence_band_restrictToHalf c m x hf hX hsmall hbig))
    exact (congrArg Canon.IsWeakEquivalence ((Category.assoc _ _ _).trans
      (congrArg (restrictToBand c (m + 1) X x _ _ ≫ ·) (Category.assoc _ _ _).symm))).mp this

end TangleGeneral.Values
