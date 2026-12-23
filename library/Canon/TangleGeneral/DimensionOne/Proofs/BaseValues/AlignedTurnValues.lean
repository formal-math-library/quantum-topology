import Canon.TangleGeneral.DimensionOne.Proofs.BaseAligned
import Canon.TangleGeneral.DimensionOne.Proofs.BaseValues.AlignedPairs
import Canon.TangleGeneral.DimensionOne.Proofs.BaseValues.CappedConfigurations

/-!
# The values at an aligned turn from based boundary data

Let the configurations over an object be equivalent to based boundary data so that the ends of the
minimum at a turn are the sides of the square and the two values are homotopic to the short
edges.  If the chosen components at the turn are those of universal caps, each value is an
equivalence on them.

## Main results

* `TangleGeneral.DimensionOne.kanComplex_pointedConfigurations`
* `TangleGeneral.DimensionOne.isWeakEquivalence_atTurn_left`, `isWeakEquivalence_atTurn_right`
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits
  HomotopicalAlgebra HigherCat
open SSet.modelCategoryQuillen
open Canon (mapSpace componentsSubcomplex)
open TangleGeneral.Values
open TangleGeneral.Glued

noncomputable section

namespace TangleGeneral.DimensionOne

variable {j : ℕ} {C : NUpleSimplicialSpace.{0} (j + 1 + (0 + 1))}
  (hC : IsTangleTarget (j + 1) (C : Local.Diagram (j + 2))) (x : C.Obj)

/-- The ends of the minimum at a turn, on the configurations over an object. -/
abbrev endsAtTurn (a : (turns (j + 1)) _⦋0⦌) :
    pointedConfigurations (timedEmpty (basePlanes (j + 1) Bool)) x ⟶
      mapSpace (cellBoundary (j + 1)) (Canon.InjectiveReplacement.obj C) :=
  lift (SSet.const a) (𝟙 _) ≫ turns (j + 1) ◁ pullback.fst _ (Pointed.constPoint _ C x) ≫
    extremumEnds (j + 1) (Canon.InjectiveReplacement.obj C) true

include hC in
/-- The configurations over an object form a Kan complex. -/
theorem kanComplex_pointedConfigurations :
    SSet.KanComplex (pointedConfigurations (timedEmpty (basePlanes (j + 1) Bool)) x) :=
  have hK : ∀ d, SSet.KanComplex (C.obj d) := fun K ↦ hC.kanComplex K.unop
  have := kanComplex_constFibre x hK (timedEmpty (basePlanes (j + 1) Bool))
  have := fibration_of_rlp (rlp_configToColours (timedEmpty (basePlanes (j + 1) Bool)) x
    (Local.isTarget_replacement hC.isNFoldSegal.1 hK))
  isFibrant_of_fibration (configToColours (timedEmpty (basePlanes (j + 1) Bool)) x)

variable (e : pointedConfigurations (timedEmpty (basePlanes (j + 1) Bool)) x ⟶
    boundaryData (C := (C : Local.Diagram (j + 2))) x)
  (a : (turns (j + 1)) _⦋0⦌)
  (hβ : e ≫ basedShapeTrace (targetPlane (C : Local.Diagram (j + 2)) x) (targetPoint C x)
      cornerBase_le_boundary squareFace squareFace_mem ≫ traceToBoundary _ _ = endsAtTurn x a)
  (P : Set (SSet.π₀ (cappedConfigurations (j + 1) (Canon.InjectiveReplacement.obj C))))
  (hP : SSet.mapπ₀ (squareFillers x e hβ) ⁻¹' (SSet.mapπ₀
      (atTurn (representableBoundaryι (cellIndex (j + 1 + (0 + 1)) (j + 1 + (0 + 1))))
        (extremumEnds (j + 1) _ true) x a) ⁻¹'
        componentsOver (representableBoundaryι _) (extremumEnds (j + 1) _ true) x P) =
    SSet.mapπ₀ (toBasedCorner x e) ⁻¹' universalBasedClasses hC x)

include hP in
/-- A value at an aligned turn is an equivalence on universal configurations, if it is homotopic
to a short edge of based universal caps. -/
theorem isWeakEquivalence_atTurn (b : Bool)
    (v : boundaryData (C := (C : Local.Diagram (j + 2))) x ⟶ kEnd (j + 1) C x)
    (hb : Canon.IsHomotopic (configToColours (timedEmpty (basePlanes (j + 1) Bool)) x ≫
      colourValue (timedBoundary_timedEmpty (basePlanes (j + 1) Bool)) x b ≫
        toPointedMapSpace x (pointCellι (j + 1))) (e ≫ v))
    (hv : Canon.IsWeakEquivalence ((componentsSubcomplex _
      (SSet.mapπ₀ (toBasedCorner x e) ⁻¹' universalBasedClasses hC x)).ι ≫
        pullback.fst _ _ ≫ e ≫ v)) :
    Canon.IsWeakEquivalence ((componentsSubcomplex _
      (SSet.mapπ₀ (atTurn (representableBoundaryι _) (extremumEnds (j + 1) _ true) x a) ⁻¹'
        componentsOver (representableBoundaryι _) (extremumEnds (j + 1) _ true) x P)).ι ≫
      pullback.fst _ _ ≫ configToColours (timedEmpty (basePlanes (j + 1) Bool)) x ≫
        colourValue (timedBoundary_timedEmpty (basePlanes (j + 1) Bool)) x b) := by
  refine (Bridge.isWeakEquivalence_iff _).2 (HigherCat.IsWeakEquivalence.of_comp_right
    (isWeakEquivalence_toPointedMapSpace x (fun K ↦ hC.kanComplex K.unop)
      (pointCellι (j + 1))) ((Bridge.isWeakEquivalence_iff _).1 ?_))
  simp only [Category.assoc] at hb ⊢
  exact (isWeakEquivalence_alignedPairs hC x e hβ _ hP v hv).congr_isHomotopic
    ((hb.symm.precomp _).precomp _)

variable (he : Canon.IsWeakEquivalence e)

include he hP in
/-- **A value at an aligned turn is an equivalence on universal configurations**, if it is homotopic
to the left short edge. -/
theorem isWeakEquivalence_atTurn_left (b : Bool)
    (hb : Canon.IsHomotopic (configToColours (timedEmpty (basePlanes (j + 1) Bool)) x ≫
      colourValue (timedBoundary_timedEmpty (basePlanes (j + 1) Bool)) x b ≫
        toPointedMapSpace x (pointCellι (j + 1))) (e ≫ boundaryLeftEnd x)) :
    Canon.IsWeakEquivalence ((componentsSubcomplex _
      (SSet.mapπ₀ (atTurn (representableBoundaryι _) (extremumEnds (j + 1) _ true) x a) ⁻¹'
        componentsOver (representableBoundaryι _) (extremumEnds (j + 1) _ true) x P)).ι ≫
      pullback.fst _ _ ≫ configToColours (timedEmpty (basePlanes (j + 1) Bool)) x ≫
        colourValue (timedBoundary_timedEmpty (basePlanes (j + 1) Bool)) x b) :=
  have := kanComplex_pointedConfigurations hC x
  isWeakEquivalence_atTurn hC x e a hβ P hP b _ hb
    (isWeakEquivalence_alignedCaps_left hC x e he)

include he hP in
/-- **A value at an aligned turn is an equivalence on universal configurations**, if it is homotopic
to the right short edge. -/
theorem isWeakEquivalence_atTurn_right (b : Bool)
    (hb : Canon.IsHomotopic (configToColours (timedEmpty (basePlanes (j + 1) Bool)) x ≫
      colourValue (timedBoundary_timedEmpty (basePlanes (j + 1) Bool)) x b ≫
        toPointedMapSpace x (pointCellι (j + 1))) (e ≫ boundaryRightEnd x)) :
    Canon.IsWeakEquivalence ((componentsSubcomplex _
      (SSet.mapπ₀ (atTurn (representableBoundaryι _) (extremumEnds (j + 1) _ true) x a) ⁻¹'
        componentsOver (representableBoundaryι _) (extremumEnds (j + 1) _ true) x P)).ι ≫
      pullback.fst _ _ ≫ configToColours (timedEmpty (basePlanes (j + 1) Bool)) x ≫
        colourValue (timedBoundary_timedEmpty (basePlanes (j + 1) Bool)) x b) :=
  have := kanComplex_pointedConfigurations hC x
  isWeakEquivalence_atTurn hC x e a hβ P hP b _ hb
    (isWeakEquivalence_alignedCaps_right hC x e he)

end TangleGeneral.DimensionOne
