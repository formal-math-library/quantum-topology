/-
The half-turn manifold as a smooth manifold.
-/
import Canon.Lemmas.Links2.HalfTurnManifold.Involution

/-!
# The half-turn manifold

The half-turn manifold is the quotient of the torus `ℝ³ / ℤ³` by the involution
`(x, y, z) ↦ (x + 1/2, -y, -z)`.  It is a closed orientable flat three-manifold with holonomy group
`ℤ/2`.

## Main definitions

* `Published2.HalfTurnManifold.Space`: the half-turn manifold, a smooth three-manifold.
* `Published2.HalfTurnManifold.proj`: the universal covering projection from `ℝ³`.

Its flat metric is in `Canon.Published2.HalfTurnManifold.Metric` and its orientation in
`Canon.Published2.HalfTurnManifold.Orientation`.
-/

open Manifold

noncomputable section

namespace Published2.HalfTurnManifold

/-- The **half-turn manifold**: the quotient of the torus `ℝ³ / ℤ³` by the involution
`(x, y, z) ↦ (x + 1/2, -y, -z)`, with the smooth structure for which the projection from the torus
is a local diffeomorphism.

See more: standard textbooks -/
def Space : Type := MulAction.orbitRel.Quotient (Subgroup.zpowers involution) (FlatTorus 3)
deriving TopologicalSpace, CompactSpace, T2Space, ChartedSpace (EuclideanSpace ℝ (Fin 3))

/-- The **universal covering projection** of the half-turn manifold: the projection from `ℝ³` to the
torus `ℝ³ / ℤ³`, followed by the projection to the quotient by the involution.

See more: standard textbooks -/
def proj (x : EuclideanSpace ℝ (Fin 3)) : Space := Quotient.mk _ (FlatTorus.proj x)

end Published2.HalfTurnManifold
