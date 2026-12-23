import Canon.TangleGeneral.Assembly.Proofs.AllDimensions

/-!
# The framed tangles are free among targets in the universe of the tangles

The tangle hypothesis gives the freeness of the framed tangles on the framed point against
targets in the universe of the tangles: evaluation at the origin classifies pointed maps into a
tangle target, and where the proper faces of the cell of the point are contractible the
endomorphisms of an object are the level of the cell.

## Main results

* `TangleGeneral.isWeakEquivalence_evalAt_point_of_isTangleTarget`
-/

open CategoryTheory Simplicial Opposite HigherCat HigherTangle

noncomputable section

namespace TangleGeneral

/-- Evaluation at the framed point is a weak equivalence for every tangle target whose levels at
the proper faces of the cell of the point are weakly contractible. Only this much of a monoidal
target is needed. -/
theorem isWeakEquivalence_evalAt_point_of_isTangleTarget {k n : ℕ}
    {Z : NUpleSimplicialSpace.{0} (k + n)} (hZ : IsTangleTarget k Z)
    (h0 : ∀ S, CubeBoundary.IsProperFace k S →
      IsWeakEquivalence (CartesianMonoidalCategory.toUnit (Z.obj (op S)))) (z : Z.Obj) :
    IsWeakEquivalence (pointedMapSpace.evalAt (Tang.empty 0 k n) Z z
      (op (cellIndex (k + n) k)) (Tang.point 0 k n)) := by
  rw [← evOrigin_comp_toCell]
  exact (Higher.evOriginEquivalence k n Z hZ z).comp
    (CubeBoundary.isWeakEquivalence_toCell hZ.kanComplex h0 z)

end TangleGeneral
