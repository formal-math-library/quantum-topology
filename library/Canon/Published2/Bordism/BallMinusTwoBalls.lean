/-
The ball with two balls removed as a bordism.
-/
import Canon.Lemmas.HandleCalculus.StandardBalls

/-!
# The ball with two balls removed

The closed ball of dimension `m + 1` with two open balls removed is a bordism from two spheres to
one sphere.  In dimension two it is the pair of pants; in dimension three it is the generating
bordism that multiplies the state space of the two-sphere.

## Main definition

* `Published2.Bordism.ballMinusTwoBalls m`: this bordism.
-/

noncomputable section

namespace Published2.Bordism

open BordismB

/-- The **ball with two balls removed** as an oriented bordism from two copies of the sphere `S^m`
to `S^m`, for `m ≥ 1`: the closed unit ball of `ℝ^(m + 1)` with its standard orientation, without
the open balls of radius `1 / 4` about `(-1 / 2, 0, …, 0)` and `(1 / 2, 0, …, 0)`.  The two
incoming spheres are the boundaries of the holes, the outgoing sphere is the unit sphere, and all
three are parametrised by `S^m` through a translation and a positive multiple of the identity.

See more: sawin-direct-sum-indecomposable-tqft p.3
Convention: a bordism of the library carries collars of its ends, which this description leaves open; some are taken, and different ones give isomorphic bordisms. -/
def ballMinusTwoBalls (m : ℕ) [NeZero m] :
    BordismB ((ClosedOrientedManifold.sphere m).sum (ClosedOrientedManifold.sphere m))
      (ClosedOrientedManifold.sphere m) :=
  Classical.choose (HandleCalculus.exists_standardBallMinusTwoBalls (m := m) NeZero.one_le)

end Published2.Bordism
