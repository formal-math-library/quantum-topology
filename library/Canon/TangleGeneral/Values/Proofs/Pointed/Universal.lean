import Canon.TangleGeneral.Values.Proofs.Cap.Right
import Canon.TangleGeneral.Values.Proofs.Cap.Seam
import Canon.TangleGeneral.Values.Proofs.Pointed.Bottom
import Canon.TangleGeneral.Values.Proofs.Pointed.Projections

/-!
# Based universal caps of a plane are based edges

In a plane all of whose edges are adjointable universal caps are determined by their left sides and
exist over those with an idle bottom, as based sides have; read backwards, the plane is one of
these, so the same holds for the right sides.  So the based universal caps are the based edges by
either of their short edges, whatever the base object.

## Main results

* `TangleGeneral.Values.isWeakEquivalence_capLeftEdge_of_adjointable`,
  `isWeakEquivalence_capRightEdge_of_adjointable`: **based universal caps are based edges.**
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open CobordismLow.DimensionTwo.DualPart (IsAdjointable)

noncomputable section

namespace TangleGeneral.Values

/-- **The left projection of based universal caps is a weak equivalence** in a plane with
adjointable edges. -/
theorem isWeakEquivalence_capLeftEdge_of_adjointable {Y : Local.Diagram 2} (hY : IsPlane Y)
    (hadj : ∀ f, IsAdjointable (NUpleSimplicialSpace.cells 1 Y) f)
    (y : NUpleSimplicialSpace.Obj Y) : Canon.IsWeakEquivalence (capLeftEdge hY y) :=
  isWeakEquivalence_capLeftEdge hY y (isWeakEquivalence_capClasses_left hY hadj) fun o ho ↦
    (isIdleEdge_bottom_of_based cornerBase_le_left ho).elim fun _ hx ↦
      mem_image_capClasses_left hY hadj o hx

variable {Y : Local.Diagram 2}

/-- **The right projection of based universal caps is a weak equivalence** in a plane with
adjointable edges. -/
theorem isWeakEquivalence_capRightEdge_of_adjointable (hY : IsPlane Y)
    (hadj : ∀ f, IsAdjointable (NUpleSimplicialSpace.cells 1 Y) f)
    (y : NUpleSimplicialSpace.Obj Y) : Canon.IsWeakEquivalence (capRightEdge hY y) :=
  isWeakEquivalence_capRightEdge hY y (isWeakEquivalence_capClasses_right hY hadj)
    fun o ho ↦ mem_image_capClasses_right hY hadj o
      (isIdleEdge_bottom_of_based cornerBase_le_right ho)

end TangleGeneral.Values
