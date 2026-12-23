import Canon.TangleGeneral.Assembly.Proofs.Targets
import Canon.TangleGeneral.Values.Proofs.PlaneAdjoints
import Canon.TangleGeneral.Values.Proofs.Pointed.Plane

/-!
# The based plane of a target for tangles

A target for tangles of codimension `j + 1` in `j + 2` directions is complete in the last one and
has adjoints for its `(j + 1)`-morphisms, which is all that the based plane needs.

## Main results

* `TangleGeneral.IsTangleTarget.isPlane_basedPlane`
* `TangleGeneral.IsTangleTarget.isAdjointable_basedPlane`
-/

open CategoryTheory Simplicial Opposite HigherCat
open CobordismLow.DimensionTwo.DualPart

noncomputable section

namespace TangleGeneral.IsTangleTarget

variable {j : ℕ} {X : Local.Diagram (j + 2)}

/-- **The based plane of an injectively fibrant target is a plane.** -/
theorem isPlane_basedPlane (hX : IsTangleTarget (j + 1) X) (hf : Canon.IsInjectivelyFibrant X)
    (x : NUpleSimplicialSpace.Obj X) : Values.IsPlane (Values.basedPlane j X x) :=
  Values.isPlane_basedPlane j x hf hX.isNFoldSegal (hX.satisfiesCSS _ le_rfl)

/-- **Every edge of the based plane of an injectively fibrant target is adjointable.** -/
theorem isAdjointable_basedPlane (hX : IsTangleTarget (j + 1) X)
    (hf : Canon.IsInjectivelyFibrant X) (x : NUpleSimplicialSpace.Obj X)
    (f : Bridge.levelPoint (NUpleSimplicialSpace.cells 1 (Values.basedPlane j X x)) 1) :
    IsAdjointable (NUpleSimplicialSpace.cells 1 (Values.basedPlane j X x)) f :=
  Values.isAdjointable_basedPlane j x hf hX.isNFoldSegal (hX.satisfiesCSS _ le_rfl)
    (Values.isAdjointable_plane (hX.admitsAdjoints (j + 1) le_rfl (Nat.lt_succ_self _))
      (Values.satisfiesCSS_plane_one j (hX.satisfiesCSS _ le_rfl))) f

end TangleGeneral.IsTangleTarget
