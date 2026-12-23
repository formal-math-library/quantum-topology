import Canon.TangleGeneral.DimensionOne.Proofs.BaseValues.AlignedCaps
import Canon.TangleGeneral.Values.Proofs.Pointed.CornerEdges

/-!
# Boundary data are pairs of endomorphisms

Based boundary data are pairs of based short edges, and based edges of the based plane are the
endomorphisms of the object.  So the two ends of boundary data are a weak equivalence.

## Main results

* `TangleGeneral.DimensionOne.isWeakEquivalence_boundaryEnds`: **boundary data are pairs of
  endomorphisms by their two ends.**
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat
open CartesianMonoidalCategory (lift)
open TangleGeneral.Values

noncomputable section

namespace TangleGeneral.DimensionOne

variable {j : ℕ} {C : Local.Diagram (j + 2)} (hC : IsTangleTarget (j + 1) C)
  (x : NUpleSimplicialSpace.Obj C)

include hC in
/-- **Boundary data are pairs of endomorphisms by their two ends.** -/
theorem isWeakEquivalence_boundaryEnds :
    Canon.IsWeakEquivalence (lift (boundaryLeftEnd x) (boundaryRightEnd x)) := by
  have hK : ∀ K, SSet.KanComplex (C.obj K) := fun K ↦ hC.kanComplex K.unop
  have h := (isWeakEquivalence_basedShortEdges (isPlane_targetPlane x hC) (targetPoint C x)).comp
    (((Bridge.isWeakEquivalence_iff _).2 (isWeakEquivalence_basedEdgeToEnd j _
      faceTrace_mem_iff_left x hK)).tensorHom
        ((Bridge.isWeakEquivalence_iff _).2 (isWeakEquivalence_basedEdgeToEnd j _
          faceTrace_mem_iff_right x hK)))
  refine (congrArg Canon.IsWeakEquivalence ?_).mp h
  exact CartesianMonoidalCategory.lift_map _ _ _ _

end TangleGeneral.DimensionOne
