/-
Half twists of the plane.
-/
import Canon.Lemmas.Topology.DiscTwist

/-!
# Half twists of the plane

A half twist turns a round disc of the plane by a half turn about its centre and is the identity
outside a larger disc with the same centre.  It exchanges the two ends of every diameter of the
inner disc.

## Main definitions

* `Published3.planeHalfTwist c ρ`: the half twist with the centre `c` and the radius `ρ`.
-/

namespace Published3

open Real

/-- The **half twist** of the complex plane with the centre `c` and the radius `ρ > 0`: the
homeomorphism that turns the closed disc of radius `ρ / 2` about `c` counterclockwise by a half turn
and fixes every point at distance at least `ρ` from `c`; in between, a circle about `c` is turned by
an angle that decreases with its radius, affinely, from `π` to `0`.

See more: khovanov-seidel-quivers-floer-cohomology p.21
See more: standard notion (B. Farb, D. Margalit, A primer on mapping class groups, 9.1.3: the half twist of a disc)
Convention: the source takes the half twist along an arc up to isotopy; here the arc is a diameter of a round disc, and the map is one homeomorphism of the class, not differentiable at the distances `ρ / 2` and `ρ`. For `ρ = 0` it is the identity, for `ρ < 0` the half turn of the whole plane. -/
noncomputable def planeHalfTwist (c : ℂ) (ρ : ℝ) : ℂ ≃ₜ ℂ where
  toFun := DiscTwist.rotate c ρ π
  invFun := DiscTwist.rotate c ρ (-π)
  left_inv z := by rw [DiscTwist.rotate_rotate, neg_add_cancel, DiscTwist.rotate_zero]
  right_inv z := by rw [DiscTwist.rotate_rotate, add_neg_cancel, DiscTwist.rotate_zero]
  continuous_toFun := DiscTwist.continuous_rotate c ρ π
  continuous_invFun := DiscTwist.continuous_rotate c ρ (-π)

end Published3
