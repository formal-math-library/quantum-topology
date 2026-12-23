import Canon.TangleGeneral.Assembly.Proofs.Replacement
import Canon.TangleGeneral.Values.Proofs.Cube
import Canon.TangleGeneral.Values.Proofs.PlaneAdjoints

/-!
# The planes of targets of tangle theories

In the last two of `j + 2` directions a target for tangles of codimension `k ≤ j + 1`, made
injectively fibrant, is a plane all of whose edges are adjointable.

## Main results

* `TangleGeneral.Values.isPlane_plane_of_isTangleTarget`,
  `isAdjointable_plane_of_isTangleTarget`.
* `TangleGeneral.Values.plane_replacement`: the plane of the cobar construction of a target.
-/

open CategoryTheory Opposite HigherCat
open HigherCat.Bridge CobordismLow.DimensionTwo.DualPart

noncomputable section

namespace TangleGeneral.Values

variable {k j : ℕ} {C : Local.Diagram (j + 2)}

/-- The plane of an injectively fibrant target is a plane. -/
theorem isPlane_plane_of_isTangleTarget (hC : IsTangleTarget k C)
    (hf : Canon.IsInjectivelyFibrant C) (hk : k ≤ j + 1) : IsPlane (plane j C) :=
  isPlane_plane hf hC.isNFoldSegal (hC.satisfiesCSS _ hk)

/-- Every edge of the plane of a target is adjointable. -/
theorem isAdjointable_plane_of_isTangleTarget (hC : IsTangleTarget k C) (hk : k ≤ j + 1)
    (f : levelPoint (NUpleSimplicialSpace.cells 1 (plane j C)) 1) :
    IsAdjointable (NUpleSimplicialSpace.cells 1 (plane j C)) f :=
  isAdjointable_plane (hC.admitsAdjoints (j + 1) hk (by omega))
    (satisfiesCSS_plane_one j (hC.satisfiesCSS _ hk)) f

/-- **The plane of the cobar construction of a target has adjointable edges.** -/
theorem plane_replacement (hC : IsTangleTarget k C) (hk : k ≤ j + 1) :
    IsPlane (plane j (Canon.InjectiveReplacement.obj C)) ∧
      ∀ f : levelPoint (NUpleSimplicialSpace.cells 1
          (plane j (Canon.InjectiveReplacement.obj C))) 1,
        IsAdjointable (NUpleSimplicialSpace.cells 1
          (plane j (Canon.InjectiveReplacement.obj C))) f :=
  ⟨isPlane_plane_of_isTangleTarget hC.replacement
      (Canon.InjectiveReplacement.isInjectivelyFibrant fun K ↦ hC.kanComplex K.unop) hk,
    isAdjointable_plane_of_isTangleTarget hC.replacement hk⟩

end TangleGeneral.Values
