import Canon.TangleGeneral.DimensionOne.Proofs.BaseValues.AlignedBoundaryEnds
import Canon.TangleGeneral.DimensionOne.Proofs.BaseValues.AlignedClasses
import Canon.TangleGeneral.DimensionOne.Proofs.BaseValues.AlignedSquare

/-!
# The values at an aligned turn from forcing data

Let the configurations over an object be equivalent to based boundary data, compatibly with the
ends of the minimum at an aligned turn, and let each value be homotopic to one of the short edges.
If the two signs read configurations with a based square as old data of that square, then
the values are equivalences on the configurations all of whose signed lifts extend.  The row of the
two ends gives such boundary data, the colours being its short edges.

## Main results

* `TangleGeneral.DimensionOne.isWeakEquivalence_atTurn_of_forcingData`
* `TangleGeneral.DimensionOne.isWeakEquivalence_atTurn_alignedBoundary`: **for the row of the two
  ends.**
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HigherCat HigherBord HigherTangle
open TangleGeneral.Generation (IsAligned Turn forgetSign cellIndex_eq_cubeIndex)
open TangleGeneral.Values
open Canon (mapSpace componentsSubcomplex)

noncomputable section

namespace TangleGeneral.DimensionOne

variable {j : ℕ} {C : NUpleSimplicialSpace.{0} (j + 1 + (0 + 1))}
  (hC : IsTangleTarget (j + 1) (C : Local.Diagram (j + 2))) (x : C.Obj)
  {β : pullback (forgetSign 0 (j + 1))
      (cappedTurn (j + 1) (Canon.InjectiveReplacement.obj C)) ⟶
    mapSpace (cellEdge (j + 1)) (Canon.InjectiveReplacement.obj C)}
  (φ : pullback β (mapSpace.precomp (cellEdgeι (j + 1)) (Canon.InjectiveReplacement.obj C)) ⟶
    mapSpace (birthBoundary (j + 1)).toDiagram (Canon.InjectiveReplacement.obj C))

include hC in
/-- **The values at an aligned turn are equivalences on the chosen components**, from based
boundary data and the forcing data of the two signs. -/
theorem isWeakEquivalence_atTurn_of_forcingData
    (e : pointedConfigurations (timedEmpty (basePlanes (j + 1) Bool)) x ⟶
      boundaryData (C := (C : Local.Diagram (j + 2))) x)
    (he : Canon.IsWeakEquivalence e) (a : (turns (j + 1)) _⦋0⦌)
    (hβ : e ≫ basedShapeTrace (targetPlane (C : Local.Diagram (j + 2)) x) (targetPoint C x)
      cornerBase_le_boundary squareFace squareFace_mem ≫ traceToBoundary _ _ = endsAtTurn x a)
    (hb : ∀ b, Canon.IsHomotopic (configToColours (timedEmpty (basePlanes (j + 1) Bool)) x ≫
        colourValue (timedBoundary_timedEmpty (basePlanes (j + 1) Bool)) x b ≫
          toPointedMapSpace x (pointCellι (j + 1))) (e ≫ boundaryLeftEnd x) ∨
      Canon.IsHomotopic (configToColours (timedEmpty (basePlanes (j + 1) Bool)) x ≫
        colourValue (timedBoundary_timedEmpty (basePlanes (j + 1) Bool)) x b ≫
          toPointedMapSpace x (pointCellι (j + 1))) (e ≫ boundaryRightEnd x))
    (s : Bool)
    (hdata : ∀ w, ∃ D : ForcingData (cellIndex_eq_cubeIndex j) φ
        ((signLift (cappedTurn (j + 1) _) s).app (op ⦋0⦌) ((turnCapped x e a hβ).app _ w))
        ((signLift (cappedTurn (j + 1) _) !s).app (op ⦋0⦌) ((turnCapped x e a hβ).app _ w)),
      SSet.π₀.mk ((toCorner (plane j _)).app (op ⦋0⦌)
          ((cubeReading j (cubeFaces_pairOld_le j) _).app (op ⦋0⦌) D.old)) =
        SSet.π₀.mk ((toBasedCorner x e ≫ pullback.fst _ _ ≫
          mapSpace.postcomp _ (basedPlaneIncl j _ _)).app (op ⦋0⦌) w))
    (b : Bool) :
    Canon.IsWeakEquivalence ((componentsSubcomplex _
      (SSet.mapπ₀ (atTurn (representableBoundaryι _) (extremumEnds (j + 1) _ true) x a) ⁻¹'
        componentsOver (representableBoundaryι _) (extremumEnds (j + 1) _ true) x
          (classesBelow (pullback.snd (forgetSign 0 (j + 1)) (cappedTurn (j + 1) _))
            (Set.range (SSet.mapπ₀ (pairFillers φ (birthBoundary (j + 1)).ι)))))).ι ≫
      pullback.fst _ _ ≫ configToColours (timedEmpty (basePlanes (j + 1) Bool)) x ≫
        colourValue (timedBoundary_timedEmpty (basePlanes (j + 1) Bool)) x b) :=
  have hP := preimage_componentsOver_eq_universalBasedClasses hC x e a hβ φ s hdata
  (hb b).elim (isWeakEquivalence_atTurn_left hC x e a hβ _ hP he b)
    (isWeakEquivalence_atTurn_right hC x e a hβ _ hP he b)

include hC in
/-- **The values at an aligned turn are equivalences on the chosen components**, when the forcing
data have the corners of the boundary data of the row of the two ends. -/
theorem isWeakEquivalence_atTurn_alignedBoundary (a : (turns (j + 1)) _⦋0⦌)
    (ha : IsAligned ((show C(ExtSimplex 0, Turn 0 (j + 1)) from a.1) (ExtSimplex.vertex 0)))
    (hdata : ∀ w, ∃ D : ForcingData (cellIndex_eq_cubeIndex j) φ
        ((signLift (cappedTurn (j + 1) _) (startSign a)).app (op ⦋0⦌)
          ((turnCapped x (alignedBoundary x (startSign a)) a
            (alignedBoundary_square x a ha)).app _ w))
        ((signLift (cappedTurn (j + 1) _) !(startSign a)).app (op ⦋0⦌)
          ((turnCapped x (alignedBoundary x (startSign a)) a
            (alignedBoundary_square x a ha)).app _ w)),
      SSet.π₀.mk ((toCorner (plane j _)).app (op ⦋0⦌)
          ((cubeReading j (cubeFaces_pairOld_le j) _).app (op ⦋0⦌) D.old)) =
        SSet.π₀.mk ((toBasedCorner x (alignedBoundary x (startSign a)) ≫ pullback.fst _ _ ≫
          mapSpace.postcomp _ (basedPlaneIncl j _ _)).app (op ⦋0⦌) w))
    (b : Bool) :
    Canon.IsWeakEquivalence ((componentsSubcomplex _
      (SSet.mapπ₀ (atTurn (representableBoundaryι _) (extremumEnds (j + 1) _ true) x a) ⁻¹'
        componentsOver (representableBoundaryι _) (extremumEnds (j + 1) _ true) x
          (classesBelow (pullback.snd (forgetSign 0 (j + 1)) (cappedTurn (j + 1) _))
            (Set.range (SSet.mapπ₀ (pairFillers φ (birthBoundary (j + 1)).ι)))))).ι ≫
      pullback.fst _ _ ≫ configToColours (timedEmpty (basePlanes (j + 1) Bool)) x ≫
        colourValue (timedBoundary_timedEmpty (basePlanes (j + 1) Bool)) x b) :=
  isWeakEquivalence_atTurn_of_forcingData hC x φ (alignedBoundary x (startSign a))
    (isWeakEquivalence_alignedBoundary hC x _) a (alignedBoundary_square x a ha)
    (fun b ↦ (Bool.eq_or_eq_not b (startSign a)).elim
      (fun h ↦ .inr (h ▸ isHomotopic_alignedBoundary_right x (startSign a)))
      fun h ↦ .inl (h ▸ isHomotopic_alignedBoundary_left x (startSign a)))
    (startSign a) hdata b

end TangleGeneral.DimensionOne
