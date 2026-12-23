import Canon.Geometry.Hyperbolic.SphereAtInfinity.Extension

/-!
# Hyperbolic translations of the Poincaré ball

The Möbius transformations of the unit ball of `ℝⁿ` that move the centre along a diameter are
translations of hyperbolic space, and this diameter is their axis.
-/

noncomputable section

namespace Published2.BallTranslation

/-- The **hyperbolic translation** of the Poincaré ball of `ℝⁿ` by the point `b` of the ball. It is
the isometry that takes the centre `0` to `b` and translates along the diameter through `b`:

`x ↦ ((1 - ‖b‖²) x + (1 + 2 ⟨b, x⟩ + ‖x‖²) b) / (1 + 2 ⟨b, x⟩ + ‖b‖² ‖x‖²)`.

The same formula extends it to the sphere at infinity, where it fixes the two ends of the diameter.

See more: standard notion (hyperbolic translation of the conformal ball model)
Convention: the formula is stated for all `b` and `x`; it is the translation for `b` in the open unit ball and `x` in the closed one. -/
def translation {n : ℕ} (b x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  PoincareBall.moebiusTranslation b x

end Published2.BallTranslation
