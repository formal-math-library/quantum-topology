/-
Surgeries along a zero-framed tube of the unknot and along that of the great circle.
-/
import Canon.Lemmas.Knot.GreatCircleTubes
import Canon.Lemmas.Knot.SphereCable
import Canon.Lemmas.Manifold3.TorusKnotSurgery.Bridge
import Canon.Surgery.Witnesses.UnknotLensSpace

/-!
# Tubes of the unknot

A surgery on the unknot does not depend on the zero-framed tube that preserves orientation.

## Main result

* `Knot.isDehnSurgery_tube_zero_of_unknot_surgery`
-/

noncomputable section

open Metric
open scoped Manifold ContDiff

namespace Knot

/-- A surgery on the unknot along a zero-framed tube that preserves orientation is a surgery with
the same coefficient along the standard tube of the great circle. -/
theorem isDehnSurgery_tube_zero_of_unknot_surgery {U : Tube unknot.toSphere}
    (hU : U.IsZeroFramed) (hU' : U.PreservesOrientation (Manifold.sphereOrientation 3))
    {p q : ℤ} {W : Type*} [TopologicalSpace W]
    (hW : Manifold3.IsDehnSurgery U (fun _ => p) (fun _ => q) W) :
    Manifold3.IsDehnSurgery (SphereTube.tube 0) (fun _ => p) (fun _ => q) W := by
  revert hW hU' hU
  revert U
  rw [← Surgery.Unknot.greatCircle_eq_unknot_toSphere]
  intro U hU hU' hW
  exact U.isDehnSurgery_of_sphereLinkingNumber_eq (SphereTube.tube 0) hU'
    (SphereTube.preservesOrientation_tube 0) (fun i => by
      rw [(U.abelianization_parallel_eq_one_iff i (U.parallelLoop i) fun _ => rfl).1 (hU i),
        ((SphereTube.tube 0).abelianization_parallel_eq_one_iff i _ fun _ => rfl).1
          ((SphereTube.tube_isZeroFramed_iff 0).2 rfl i)]) hW

end Knot

end
