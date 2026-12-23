import Canon.TangleGeneral.DimensionOne.Proofs.AlignedObjects
import Canon.TangleGeneral.DimensionOne.Proofs.BaseValues.AlignedValues
import Canon.TangleGeneral.DimensionOne.Proofs.BaseValues.MaximumBoundary

/-!
# Evaluation at the origin of a target, from forcing data

For a target of tangles the plane in the last two directions is complete in the last one and has
adjointable edges.  Every component of configurations over an aligned turn has one over an object.
So evaluation at the origin is a weak equivalence in dimension one as soon as a map reads the
boundaries of births and the based squares of aligned turns have forcing data, with corners the
boundary data of their two ends at an object.

## Main results

* `TangleGeneral.DimensionOne.isWeakEquivalence_evOrigin_of_forcingData`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HomotopicalAlgebra HigherCat
  HigherBord HigherTangle
open CartesianMonoidalCategory (fst toUnit)
open SSet.modelCategoryQuillen
open Canon (mapSpace componentsSubcomplex)
open TangleGeneral.Local (Sub toPairs)
open TangleGeneral.Generation

noncomputable section

namespace TangleGeneral.DimensionOne

variable {k : ℕ}

/-- **Evaluation at the origin in dimension one, from forcing data at aligned turns.** -/
theorem isWeakEquivalence_evOrigin_of_forcingData {C : NUpleSimplicialSpace.{0} (k + 1 + 1)}
    (hC : IsTangleTarget (k + 1) C)
    (φ : pullback (signedEnds (k + 1) (Canon.InjectiveReplacement.obj C))
      (mapSpace.precomp (cellEdgeι (k + 1)) (Canon.InjectiveReplacement.obj C)) ⟶
      mapSpace (birthBoundary (k + 1)).toDiagram (Canon.InjectiveReplacement.obj C))
    (hφ : Canon.IsHomotopic
      ((mapSpace.tensorEquiv _ (Canon.InjectiveReplacement.obj C) (signedTurns (k + 1)) _).symm
        (Values.configurationFiller (isAttached_maximumFamily (k + 1)).comm _
          (signedFamily_minimaSection (configSection_minimumFamily (k + 1) _)
            (toPairs _ (isAttached_minimumFamily (k + 1)).comm) (pullback.lift_fst _ _ _)) ≫ φ))
      (mapSpace.precomp (birthAttaching (k + 1)) (Canon.InjectiveReplacement.obj C)))
    (hcorner : ∀ (x : C.Obj) (a : (turns (k + 1)) _⦋0⦌)
      (ha : IsAligned ((show C(ExtSimplex 0, Turn 0 (k + 1)) from a.1) (ExtSimplex.vertex 0))) w,
      ∃ D : ForcingData (cellIndex_eq_cubeIndex k) φ
        ((signLift (cappedTurn (k + 1) _) (startSign a)).app (op ⦋0⦌)
          ((turnCapped x (alignedBoundary x (startSign a)) a
            (alignedBoundary_square x a ha)).app _ w))
        ((signLift (cappedTurn (k + 1) _) !(startSign a)).app (op ⦋0⦌)
          ((turnCapped x (alignedBoundary x (startSign a)) a
            (alignedBoundary_square x a ha)).app _ w)),
      SSet.π₀.mk ((Values.toCorner (Values.plane k _)).app (op ⦋0⦌)
          ((Values.cubeReading k (Values.cubeFaces_pairOld_le k) _).app (op ⦋0⦌) D.old)) =
        SSet.π₀.mk ((toBasedCorner x (alignedBoundary x (startSign a)) ≫ pullback.fst _ _ ≫
          mapSpace.postcomp _ (Values.basedPlaneIncl k _ _)).app (op ⦋0⦌) w))
    (x : C.Obj) : HigherCat.IsWeakEquivalence (evOrigin (k + 1) 1 C x) :=
  have hK : ∀ d, SSet.KanComplex (C.obj d) := fun d ↦ hC.kanComplex d.unop
  isWeakEquivalence_evOrigin_of_cells hC.isNFoldSegal.1 hK
    (signedFamily_minimaSection (configSection_minimumFamily (k + 1) _)
      (toPairs _ (isAttached_minimumFamily (k + 1)).comm) (pullback.lift_fst _ _ _))
    φ hφ (exists_isWeakEquivalence_pairFillers_fibre_of_basedData hC φ fun x a ha w ↦
      (hcorner x a ha w).elim fun D _ ↦ ⟨D⟩)
    (fun x t ↦ (exists_isAligned_turn_vertex t).imp fun a ha ↦ ⟨ha.1,
      fun b ↦ isWeakEquivalence_atTurn_alignedBoundary hC x φ a ha.2 (hcorner x a ha.2) b⟩) x

end TangleGeneral.DimensionOne
