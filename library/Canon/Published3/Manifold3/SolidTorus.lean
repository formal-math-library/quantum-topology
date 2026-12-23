/-
The core circle, the meridian discs and the orientation of the solid torus.
-/
import Canon.Manifold.Orientation.ModelChange
import Canon.Published3.Manifold3.SolidTorus.Basic
import Canon.Surface.Torus

/-!
# Core, meridian discs and orientation of the solid torus

The solid torus `S¹ × D²` is the smooth 3-manifold `Published3.SolidTorus`; here are its core
circle, its meridian discs and its orientation.

## Main definitions

* `Published3.SolidTorus.core`: the core circle.
* `Published3.SolidTorus.meridianDisc`: the meridian discs.
* `Published3.SolidTorus.orientation`: the standard orientation of the solid torus.
-/

open scoped Manifold
open Manifold

noncomputable section

namespace Published3

namespace SolidTorus

/-- The **core circle** `S¹ × {0}` of the solid torus, with its parametrisation `z ↦ (z, 0)`.

See more: turaev-surgery-formula-torsions-sw p.5
Convention: of the circles `S¹ × pt` with a point of the disc, the one through its centre. -/
def core (z : Circle) : SolidTorus := mk z (Published2.ClosedBall.mk 0 (by simp))

/-- The **meridian disc** `{z} × D²` of the solid torus over the point `z` of the circle, with its
parametrisation `w ↦ (z, w)`.

See more: turaev-surgery-formula-torsions-sw p.5
See more: cmrss-reshetikhin-turaev-tqfts p.28
Convention: the disc has the orientation of `D²` by its parametrisation; the second source takes the discs over `i` and `-i` and gives the second one the opposite orientation. -/
def meridianDisc (z : Circle) (w : Published2.ClosedBall 2) : SolidTorus := mk z w

/-- The **standard orientation** of the solid torus `S¹ × D²`: the product of the counterclockwise
orientation of the circle and the standard orientation of the disc.

See more: standard textbooks
Convention: the circle factor comes first; as the disc has even dimension, the other order gives the same orientation. -/
def orientation : Manifold.Orientation (𝓡∂ 3) SolidTorus :=
  ModelChange.orientation
    (contMDiffOn_euclideanProdHalfSpace solidTorusCoordinates solidTorusCoordinates_inr_zero 1 _)
    (contMDiffOn_euclideanProdHalfSpace_symm solidTorusCoordinates solidTorusCoordinates_inr_zero
      1 _)
    (Surface.circleOrientation.prod (Published2.ClosedBall.orientation 2))

end SolidTorus

end Published3
