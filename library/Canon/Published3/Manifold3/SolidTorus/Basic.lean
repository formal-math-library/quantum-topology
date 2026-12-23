/-
The solid torus as a smooth 3-manifold with boundary.
-/
import Canon.Lemmas.Manifold.ProdHalfSpace
import Canon.Published2.ClosedBall.Basic
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# The solid torus as a manifold

The solid torus `S¹ × D²` is a smooth 3-manifold with boundary.  Mathlib charts a product over the
product of the two model spaces; here the product is charted over the half-space of dimension
three, as a 3-manifold with boundary usually is.

## Main definitions

* `Published3.SolidTorus`: the solid torus.
* `Published3.SolidTorus.mk`: its points.
-/

open scoped Manifold
open Manifold

noncomputable section

namespace Published3

/-- The order of the three coordinates of a chart of `S¹ × D²`: the two of the disc first, that of
the circle last. -/
def solidTorusCoordinates : Fin 1 ⊕ Fin 2 ≃ Fin 3 :=
  (Equiv.sumComm (Fin 1) (Fin 2)).trans finSumFinEquiv

theorem solidTorusCoordinates_inr_zero : solidTorusCoordinates (Sum.inr 0) = 0 := rfl

/-- The **solid torus** `S¹ × D²`, the product of the unit circle and the closed unit disc of the
plane, as a smooth 3-manifold with boundary: its charts are the products of the charts of the two
factors, read in the half-space of dimension three.

See more: purcell-hyperbolic-knot-theory p.159
See more: turaev-surgery-formula-torsions-sw p.5
Convention: the circle factor comes first. -/
abbrev SolidTorus : Type :=
  EuclideanProdOverHalfSpace solidTorusCoordinates solidTorusCoordinates_inr_zero
    (Circle × Published2.ClosedBall 2)

/-- The point `(z, w)` of the solid torus, for a point `z` of the circle and a point `w` of the
disc. -/
def SolidTorus.mk (z : Circle) (w : Published2.ClosedBall 2) : SolidTorus :=
  ModelChange.equiv _ _ _ (z, w)

end Published3
