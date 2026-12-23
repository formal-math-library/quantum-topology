/-
The solid torus as a bordism from the empty surface to the torus.
-/
import Canon.Bordism.Ends
import Canon.Bordism.TwoBordism
import Canon.Bordism.TwoDim
import Canon.Surface.Torus

/-!
# The solid torus as a bordism

The boundary of the solid torus `S¹ × D²` is the torus `S¹ × S¹`.  So the solid torus is a
2-morphism of the oriented bordism bicategory, from the empty surface to the torus.

## Main definition

* `Published3.IsSolidTorus W e`: the 2-morphism `W` is the solid torus.
-/

open scoped Manifold ContDiff

namespace Published3

open BordismB

/-- The bordism `W` from the surface `S` to the surface `T` is the **solid torus** `S¹ × D²`, the
surface `T` being identified by `e` with its boundary, the torus `S¹ × S¹`: the surface `S` has no
points, and a diffeomorphism from `W` to the product of the circle and the disc preserves
orientation and agrees with `e` on `T`.

See more: standard textbooks
Convention: the circle is the first factor, with the counterclockwise orientation; the disc `D²` with its boundary circle is `BordismB.disc`. -/
def IsSolidTorus {M N : ClosedOrientedManifold 1} {S T : BordismB M N} (W : TwoBordism S T)
    (e : T.carrier → Circle × Circle) : Prop :=
  IsEmpty S.carrier ∧
    ∃ ψ : W.carrier ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ 2), (𝓡 1).prod (𝓡∂ 2)⟯ Circle × disc.carrier,
      W.orientation.Preserves (Surface.circleOrientation.prod disc.orientation) ψ ∧
      ∀ y, ψ (W.targetCollar (Manifold.halfLineMk 0, y)) = ((e y).1, disc.outEnd (e y).2)

end Published3
