/-
Cutting a ball out of a bordism.
-/
import Canon.Bordism.Domain
import Canon.Bordism.Empty
import Canon.Lemmas.Bordism.SphereLagrangian
import Canon.Published3.Manifold.EmbeddedBall

/-!
# Cutting a ball out of a bordism

An embedded ball of a bordism `W` from the empty manifold to `N` can be cut out.  What remains is a
bordism from the sphere to `N`, and `W` is its composite with the ball.

## Main definition

* `Published3.IsBallCutOut W b V ι`: the bordism `V` is `W` with the embedded ball `b` cut out.
-/

namespace Published3

open BordismB ClosedOrientedManifold

variable {m : ℕ} {N : ClosedOrientedManifold m}

/-- The bordism `V` from the sphere `S^m` to `N` is the bordism `W` from the empty manifold to `N`
with the embedded ball `b` **cut out**: the embedding `ι` identifies `V` with the complement in `W`
of the image under `b` of the open unit ball.  The incoming sphere of `V` is the boundary of this
ball, read through `b`, and the outgoing end of `V` is that of `W`.

See more: carqueville-runkel-introductory-lectures-tqft p.15
Convention: `W` and `V` are the bordisms `M` and `M̃` of the source; the bordisms are manifolds here, not classes of manifolds up to diffeomorphism, and `W` need not be connected. -/
def IsBallCutOut (W : BordismB (empty m) N) (b : EuclideanSpace ℝ (Fin (m + 1)) → W.carrier)
    (V : BordismB (sphere m) N) (ι : V.carrier → W.carrier) : Prop :=
  IsEmbeddedBall W.orientation b ∧
    (IsDomain W.orientation V ι ∧ Set.range ι = (b '' Metric.ball 0 1)ᶜ) ∧
    (∀ z : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1, ι (V.inEnd z) = b z) ∧
    ∀ y, ι (V.outEnd y) = W.outEnd y

end Published3
