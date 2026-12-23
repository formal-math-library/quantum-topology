import Canon.TangleGeneral.Labels.Proofs.Excision.Motions
import Canon.TangleGeneral.Values.Proofs.Hemispheres.Glue

/-!
# The two halves of the boundary sphere are local in all its tangles

The sphere without either pole is open and the two cover it, so by excision the tangles labelled in
one of the halves include locally in all tangles labelled by the sphere.

## Main results

* `TangleGeneral.Values.isLocal_union_halfSub`
-/

open CategoryTheory HigherTangle
open TangleGeneral.Labels
open TangleGeneral.Local (Sub IsLocal)

noncomputable section

namespace TangleGeneral.Values

variable (c m : ℕ)

/-- The sphere without a point is open. -/
theorem isOpen_offPole (v : RadiusSphere m) : IsOpen (offPole m v) :=
  isOpen_ne.preimage continuous_subtype_val

/-- **The halves are local in all tangles labelled by the sphere.** -/
theorem isLocal_union_halfSub :
    IsLocal (Sub.union (halfSub c m (southPole m)) (halfSub c m (northPole m))).ι :=
  isLocal_union_labelSub_of_isOpen (π := spherePlane c m) (isOpen_offPole m _) (isOpen_offPole m _)
    (Set.eq_univ_of_forall fun p ↦
      Set.eq_univ_iff_forall.1 (halfLabels_union c m) (sphereLabel c m p))

end TangleGeneral.Values
