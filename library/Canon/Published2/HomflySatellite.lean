/-
The Homfly satellite invariants of framed links.
-/
import Canon.Homfly.FramedPolynomial
import Canon.Homfly.Satellite
import Canon.Homfly.SkeinPushMap

/-!
# The Homfly satellite invariants of framed links

Elements of the skein of the annulus, one for each component of a framed link, are placed along the
components.  This gives an element of the skein of space, the satellite.  Its framed Homfly
polynomial is a scalar that depends linearly on each of the patterns.

## Main definitions

* `Published2.HomflySatellite.IsValue x v z L Q y`: the scalar `y` is the invariant of the framed
  link `L` with the patterns `Q`.
-/

namespace Published2.HomflySatellite

open Homfly

/-- The scalar `y` is the **Homfly satellite invariant** of the framed link `L` whose component `i`
is decorated by the pattern `Q i`, an element of the skein of the annulus: it is the framed Homfly
polynomial of the satellite, which is formed by placing the patterns in disjoint tubes around the
components, following the framing.

See more: morton-manchon-geometrical-relations-plethysms p.2
See more: maulik-stable-pairs-homfly p.13
See more: maulik-stable-pairs-homfly p.14
See more: aiston-morton-idempotents-hecke p.25
Convention: links lie in three-space, the empty link has the value `1`, and a closed braid in the annulus runs the same way as the component; the parameters are units `x`, `v` and an element `z` of any commutative ring, and there is no value if the skein of space is not free on the empty link. -/
def IsValue {R : Type*} [CommRing R] (x v : Rˣ) (z : R) {k : ℕ}
    (L : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) k)
    (Q : Fin k → ClosedSkein Annulus.region x v z) (y : R) : Prop :=
  ∃ X, IsFramedHomflyPolynomial x v z X ∧
    ∃ (E : Fin k → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
      (hE : IsTubularFamily L E), X (ClosedSkein.pushMap hE.isEmbeddingFamily x v z Q) = y

end Published2.HomflySatellite
