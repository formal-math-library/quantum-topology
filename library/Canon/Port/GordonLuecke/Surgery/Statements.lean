/-
The surgery theorem of Gordon and Luecke, to be proved without the bridge: statement.
-/
import Canon.Manifold3.DehnSurgeryAlong
import Canon.Knot.Peripheral
import Canon.Knot.Ambient
import Canon.Knot.SphereUnknot

/-!
# The surgery theorem of Gordon and Luecke, for an independent proof

If surgery on a tame knot in the 3-sphere along a slope other than the meridian of the knot
returns the 3-sphere, then a homeomorphism of the 3-sphere carries the knot onto the great
circle `Knot.sphereUnknot`.

The type of the theorem is that of
`Knot.coarseEquivalent_unknot_of_isDehnSurgeryAlong_homeomorph_sphere`, under a name of its own
so that it can have a proof resting on this library's lemmas only.  As there, a knot is a subset
of the unit sphere of Euclidean 4-space with a tube `ν`, and a slope is given by its coprime
coordinates `p`, `q` in the meridian and the longitude of that tube.
-/

open Metric

namespace Knot

/-- The surgery theorem.  Let `K` be a knot in the 3-sphere and `ν` a tube of `K`, that is a
closed tubular neighbourhood with core `K`, so that `K` is tame.  Let `p` and `q` be the
coordinates of a slope on the boundary torus in the meridian and the longitude of the tube, with
`q ≠ 0`: the slope is not the meridian.  If the Dehn surgery `W` along the tube with this slope
is homeomorphic to the 3-sphere, then some homeomorphism of the 3-sphere, which may reverse
orientation, maps `K` onto the unknot.

Catalogue: qt-thm-w-port-gordon-luecke-surgery-theorem -/
theorem coarseEquivalent_sphereUnknot_of_isDehnSurgeryAlong_homeomorph_sphere
    (K : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (ν : Circle × closedBall (0 : ℂ) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (hν : IsTube K ν) (p q : ℤ) (hq : q ≠ 0) (W : Type*) [TopologicalSpace W]
    (hW : Manifold3.IsDehnSurgeryAlong ν p q W)
    (hS : Nonempty (W ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    CoarseEquivalent K sphereUnknot :=
  sorry

end Knot
