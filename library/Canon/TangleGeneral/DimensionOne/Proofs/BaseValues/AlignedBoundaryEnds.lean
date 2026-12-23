import Canon.CobordismLow.DimensionTwo.Proofs.Slices.HomotopicLift
import Canon.TangleGeneral.DimensionOne.Proofs.BaseValues.AlignedBoundary
import Canon.TangleGeneral.DimensionOne.Proofs.BaseValues.AlignedTurnValues
import Canon.TangleGeneral.DimensionOne.Proofs.BaseValues.BoundaryEnds
import Canon.TangleGeneral.DimensionOne.Proofs.BaseValues.ColourValues

/-!
# Configurations at an aligned turn are based boundary data

Configurations over an object are pairs of values in the two colours, based boundary data are
pairs of endomorphisms by their short edges, and the short edges of the boundary data of a
configuration are its values up to homotopy.  So the configurations are the boundary data.

## Main results

* `TangleGeneral.DimensionOne.isWeakEquivalence_alignedBoundary`: **configurations at an aligned
  turn are based boundary data.**
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits
  HomotopicalAlgebra HigherCat
open SSet.modelCategoryQuillen
open TangleGeneral.Values

noncomputable section

namespace TangleGeneral.DimensionOne

variable {j : ℕ} {C : NUpleSimplicialSpace.{0} (j + 1 + (0 + 1))}
  (hC : IsTangleTarget (j + 1) (C : Local.Diagram (j + 2))) (x : C.Obj)

include hC in
/-- **Configurations at an aligned turn are based boundary data.** -/
theorem isWeakEquivalence_alignedBoundary (s : Bool) :
    Canon.IsWeakEquivalence (alignedBoundary x s) := by
  have hK : ∀ d, SSet.KanComplex (C.obj d) := fun K ↦ hC.kanComplex K.unop
  have hS : IsNUpleSegal C := hC.isNFoldSegal.1
  let T := toPointedMapSpace x (representableBoundaryι.{0} (cellIndex (j + 1 + (0 + 1)) (j + 1)))
  let c := fun b ↦ configToColours (timedEmpty (basePlanes (j + 1) Bool)) x ≫
    colourValue (timedBoundary_timedEmpty (basePlanes (j + 1) Bool)) x b
  have hc : Canon.IsWeakEquivalence (configToColours (timedEmpty (basePlanes (j + 1) Bool)) x) :=
    (Bridge.isWeakEquivalence_iff _).2 (CobordismLow.isWeakEquivalence_of_rlp fun i _ ↦
      rlp_configToColours (timedEmpty (basePlanes (j + 1) Bool)) x
        (Local.isTarget_replacement hS hK) i (MorphismProperty.monomorphisms.infer_property i))
  have h₂ : Canon.IsWeakEquivalence (lift (c true) (c false)) := by
    rw [← comp_lift]
    exact hc.comp ((Bridge.isWeakEquivalence_iff _).2
      (CobordismLow.isWeakEquivalence_of_rlp fun i _ ↦
      rlp_timedColours C x hS hK i (MorphismProperty.monomorphisms.infer_property i)))
  have hT : Canon.IsWeakEquivalence T :=
    (Bridge.isWeakEquivalence_iff _).2 (isWeakEquivalence_toPointedMapSpace x hK _)
  have h₃ : Canon.IsWeakEquivalence (lift (c (!s) ≫ T) (c s ≫ T)) := by
    have h : Canon.IsWeakEquivalence (lift (c (!s)) (c s)) := by
      cases s
      · exact h₂
      · have := h₂.comp ((Bridge.isWeakEquivalence_iff _).2
          (HigherCat.isWeakEquivalence_of_isIso (β_ (constFibre _ x) (constFibre _ x)).hom))
        rwa [CartesianMonoidalCategory.lift_braiding_hom] at this
    have h' := h.comp (hT.tensorHom hT)
    rwa [CartesianMonoidalCategory.lift_map] at h'
  have : SSet.KanComplex (kEnd (j + 1) (C : Local.Diagram (j + 2)) x) :=
    Local.kanComplex_pointedMapSpace _ hK x
  have h₄ : Canon.IsWeakEquivalence (alignedBoundary x s ≫
      lift (boundaryLeftEnd (C := (C : Local.Diagram (j + 2))) x) (boundaryRightEnd x)) := by
    rw [comp_lift]
    refine h₃.congr_isHomotopic (CobordismLow.Slices.isHomotopic_lift ?_ ?_)
    · simpa only [c, Category.assoc] using isHomotopic_alignedBoundary_left x s
    · simpa only [c, Category.assoc] using isHomotopic_alignedBoundary_right x s
  exact (Bridge.isWeakEquivalence_iff _).2 (HigherCat.IsWeakEquivalence.of_comp_right
    ((Bridge.isWeakEquivalence_iff _).1 (isWeakEquivalence_boundaryEnds hC x))
    ((Bridge.isWeakEquivalence_iff _).1 h₄))

end TangleGeneral.DimensionOne
