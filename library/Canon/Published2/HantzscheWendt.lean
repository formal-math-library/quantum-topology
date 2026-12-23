/-
The Hantzsche–Wendt manifold as a smooth manifold.
-/
import Canon.Lemmas.Links2.HantzscheWendt.Action

/-!
# The Hantzsche–Wendt manifold

The Hantzsche–Wendt manifold is the quotient of the torus `ℝ³ / ℤ³` by the free action of
`ℤ/2 × ℤ/2` by screw motions.  It is a closed orientable flat three-manifold, and `ℝ³` is its
universal covering.

## Main definitions

* `Published2.HantzscheWendt.Space`: the Hantzsche–Wendt manifold, a smooth three-manifold.
* `Published2.HantzscheWendt.proj`: the universal covering projection from `ℝ³`.

Its orientation is in `Canon.Published2.HantzscheWendt.Orientation`.
-/

open Manifold

noncomputable section

namespace Published2.HantzscheWendt

attribute [local instance] torusAction continuousConstVAdd isCancelVAdd

/-- The **Hantzsche–Wendt manifold**: the quotient of the torus `ℝ³ / ℤ³` by the action of
`ℤ/2 × ℤ/2` by screw motions, with the smooth structure for which the projection from the torus is a
local diffeomorphism.

See more: standard textbooks -/
def Space : Type := AddAction.orbitRel.Quotient (ZMod 2 × ZMod 2) (FlatTorus 3)
deriving TopologicalSpace, CompactSpace, T2Space, ChartedSpace (EuclideanSpace ℝ (Fin 3))

/-- The **universal covering projection** of the Hantzsche–Wendt manifold: the projection from `ℝ³`
to the torus `ℝ³ / ℤ³`, followed by the projection to the quotient by `ℤ/2 × ℤ/2`.

See more: standard textbooks -/
def proj (x : EuclideanSpace ℝ (Fin 3)) : Space := Quotient.mk _ (FlatTorus.proj x)

end Published2.HantzscheWendt
