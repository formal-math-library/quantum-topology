import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# The exponential covering map of the circle

The unit circle of the plane and the map `ℝ → S¹`, `s ↦ (cos 2πs, sin 2πs)`, which winds the
line around the circle once for every unit of length.
-/

namespace ExponentialCovering

/-- The unit circle of the plane: the points `(x, y)` of `ℝ × ℝ` with `x ^ 2 + y ^ 2 = 1`. -/
def circle : Set (ℝ × ℝ) :=
  {z | z.1 ^ 2 + z.2 ^ 2 = 1}

/-- The point `(cos θ, sin θ)` of the unit circle at angle `θ`. -/
noncomputable def point (θ : ℝ) : circle :=
  ⟨(Real.cos θ, Real.sin θ), Real.cos_sq_add_sin_sq θ⟩

end ExponentialCovering

/-- The exponential covering map `p : ℝ → S¹` onto the unit circle of the plane: it sends a
real number `s` to the point `(cos 2πs, sin 2πs)`.
See more: standard textbooks -/
noncomputable def exponentialCoveringMap (s : ℝ) : ExponentialCovering.circle :=
  ExponentialCovering.point (2 * Real.pi * s)
