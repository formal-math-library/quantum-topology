import Canon.Topology.Covering.InfiniteCyclicCover

/-!
# Infinite cyclic covers induced by maps to the circle

A continuous map `φ` from a space `X` to the circle `ℝ / ℤ` pulls back the covering of the circle
by the line to a covering of `X`.

## Main definitions

* `Published2.Covering.CircleInduced φ`: the infinite cyclic cover of `X` induced by `φ`.
* `Published2.Covering.CircleInduced.proj φ`: its projection to `X`.
* `Published2.Covering.CircleInduced.downShift φ`: its covering transformation that lowers the
  real coordinate by one.
-/

namespace Published2.Covering

variable {X : Type*} [TopologicalSpace X]

/-- The *infinite cyclic cover* of a space `X` induced by a continuous map `φ` from `X` to the
circle `ℝ / ℤ`: the fibre product of `φ` and the quotient map from `ℝ` to the circle, with the
topology of a subspace of `X × ℝ`.

See more: hutchings-lee-circle-valued-morse-sw p.4
Convention: `X` is any space, where the source has a compact oriented Riemannian manifold, and the cover need not be connected. -/
def CircleInduced (φ : C(X, AddCircle (1 : ℝ))) : Set (X × ℝ) :=
  φ.infiniteCyclicCover

namespace CircleInduced

/-- The projection of the infinite cyclic cover induced by `φ` to the space `X`.

See more: hutchings-lee-circle-valued-morse-sw p.4 -/
def proj (φ : C(X, AddCircle (1 : ℝ))) : C(CircleInduced φ, X) :=
  ContinuousMap.infiniteCyclicCover.proj _

/-- The covering transformation of the infinite cyclic cover induced by `φ` that shifts its points
down, `(x, t) ↦ (x, t - 1)`.

See more: hutchings-lee-circle-valued-morse-sw p.4 -/
def downShift (φ : C(X, AddCircle (1 : ℝ))) : CircleInduced φ ≃ₜ CircleInduced φ :=
  ContinuousMap.infiniteCyclicCover.downShift _

end CircleInduced

end Published2.Covering
