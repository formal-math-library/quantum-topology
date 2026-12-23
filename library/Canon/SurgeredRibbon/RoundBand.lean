/-
Round unknotted ribbons with a given framing number.
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Round ribbons

The standard unknotted ribbon with framing number `k`: a round circle in a plane of constant
first coordinate, with the unit normal vector field that turns `k` times about the circle in the
positive sense.  As a ribbon without colour and direction it is the set of its points, each with
the tangent line and the framing vectors, in the form used for surgery ribbons.

## Main definitions

* `RibbonGraphB.roundCircle`, `RibbonGraphB.roundTangent`, `RibbonGraphB.roundFraming`: the
  circle, its unit tangent vector and the framing that turns `k` times.
* `RibbonGraphB.roundBand`: the round ribbon with framing number `k`.
-/

noncomputable section

namespace RibbonGraphB

/-- The point at the parameter `s` of the round circle of centre `q` and radius `ρ` in the plane
of first coordinate `q.1`. The parameters in `[0, 1]` run through the circle once. -/
def roundCircle (q : ℝ × ℝ × ℝ) (ρ s : ℝ) : ℝ × ℝ × ℝ :=
  (q.1, q.2.1 + ρ * Real.cos (2 * Real.pi * s), q.2.2 + ρ * Real.sin (2 * Real.pi * s))

/-- The unit tangent vector, at the parameter `s`, of the round circles in the planes of
constant first coordinate, in the direction of growing parameters. -/
def roundTangent (s : ℝ) : ℝ × ℝ × ℝ :=
  (0, -Real.sin (2 * Real.pi * s), Real.cos (2 * Real.pi * s))

/-- The framing with framing number `k` of these round circles, at the parameter `s`: the unit
normal vector that is the normal `(1, 0, 0)` of the plane of the circle at `s = 0` and turns
`k` times about the circle as `s` runs through `[0, 1]`, from the normal of the plane towards
the outward radius, which is the positive sense about the tangent vector. For `k = 0` it is the
constant normal of the plane. -/
def roundFraming (k : ℤ) (s : ℝ) : ℝ × ℝ × ℝ :=
  (Real.cos (2 * Real.pi * k * s), Real.sin (2 * Real.pi * k * s) * Real.cos (2 * Real.pi * s),
    Real.sin (2 * Real.pi * k * s) * Real.sin (2 * Real.pi * s))

/-- The round unknotted ribbon with framing number `k`, of centre `q` and radius `ρ`, without
colour and direction: the set of all `(p, τ, n)` such that `p` is a point of the round circle,
`τ` is a non-zero multiple of its unit tangent vector at `p`, and `n` is a positive multiple of
the framing vector at `p`, up to adding a multiple of the tangent vector. -/
def roundBand (q : ℝ × ℝ × ℝ) (ρ : ℝ) (k : ℤ) :
    Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) :=
  {z | ∃ s a b c : ℝ, a ≠ 0 ∧ 0 < b ∧
    z = (roundCircle q ρ s, a • roundTangent s, b • roundFraming k s + c • roundTangent s)}

end RibbonGraphB
