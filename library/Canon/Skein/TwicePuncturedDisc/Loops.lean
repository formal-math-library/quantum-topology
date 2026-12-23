/-
The five framed knots over the twice-punctured disc in the product-to-sum formula for
Chebyshev-threaded curves.
-/
import Canon.Lemmas.Skein.TwicePuncturedDisc
import Canon.Skein.VerticalBand
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Loops over the twice-punctured disc

The product-to-sum formula of Bonahon–Wong and Lê for Chebyshev-threaded curves compares five
framed knots in the thickened twice-punctured disc: the loops around the first hole, around the
second hole and around both, and the two knots whose diagram is a figure-eight curve with one
double point, which differ by the choice of the upper branch at the double point.

The curves lie in the interior of the twice-punctured disc `D`, an open subset of the plane and
so a surface without boundary.  Each knot carries the vertical framing and is given by a
parametrised band from `ℝ × ℝ` to the product of this interior with `ℝ`, the band
`Skein.verticalBand` of half-width `1 / 4` over an explicit closed plane curve of period `1`.  For
the three round loops the height is zero; over the figure-eight curve the height is
`± cos (2 π t)`, which separates the two branches at the double point.

## Main definitions

* `Skein.TwicePuncturedDisc.firstLoop`, `secondLoop`, `outerLoop`: the round loops `x₁`, `x₂`
  and `y`.
* `Skein.TwicePuncturedDisc.eightLoop`, `eightLoopBar`: the knots `γ` and `γ̄` over the
  figure-eight curve.
-/

open Real TopologicalSpace

noncomputable section

namespace Skein.TwicePuncturedDisc

open Classical in
/-- The point `p` of the plane as a point of the interior of the twice-punctured disc.  A point
of the plane that is not in this interior is sent to the centre of the disc. -/
def toDisc (p : EuclideanSpace ℝ (Fin 2)) : Opens.interior twicePuncturedDisc :=
  if h : p ∈ Opens.interior twicePuncturedDisc then ⟨p, h⟩
  else ⟨0, zero_mem_interior_twicePuncturedDisc⟩

/-- On points of the interior of the twice-punctured disc, `toDisc` is the identity. -/
theorem coe_toDisc {p : EuclideanSpace ℝ (Fin 2)} (h : p ∈ Opens.interior twicePuncturedDisc) :
    (toDisc p : EuclideanSpace ℝ (Fin 2)) = p := by
  simp [toDisc, h]

/-- The angle `2πt`, which runs once around the circle as `t` goes from `0` to `1`. -/
def angle (t : ℝ) : ℝ := 2 * π * t

/-- The loop `x₁` around the first hole, as a framed knot in the thickened disc: the knot with
the vertical framing, at the height `0`, over the circle of radius `5 / 4` about the centre
`(-2, 0)` of the hole, a circle in the interior of the twice-punctured disc.  The circle is run
through once, counterclockwise, as the first parameter goes from `0` to `1`.

See more: le-roots-of-unity p.11
Convention: the closed curve is recorded as the vertically framed knot `verticalBand _ _ (1 / 4)`, of period `1`, over a circle in the interior of the disc, where `toDisc` is the identity; the radius `5 / 4`, the direction of travel and the height `0` are choices within the isotopy class. -/
def firstLoop : ℝ × ℝ → Opens.interior twicePuncturedDisc × ℝ :=
  verticalBand (fun t => toDisc !₂[-2 + 5 / 4 * cos (angle t), 5 / 4 * sin (angle t)])
    (fun _ => 0) (1 / 4)

/-- The loop `x₂` around the second hole, as a framed knot in the thickened disc: the knot with
the vertical framing, at the height `0`, over the circle of radius `5 / 4` about the centre
`(2, 0)` of the hole, a circle in the interior of the twice-punctured disc.  The circle is run
through once, counterclockwise, as the first parameter goes from `0` to `1`.

See more: le-roots-of-unity p.11
Convention: the closed curve is recorded as the vertically framed knot `verticalBand _ _ (1 / 4)`, of period `1`, over a circle in the interior of the disc, where `toDisc` is the identity; the radius `5 / 4`, the direction of travel and the height `0` are choices within the isotopy class. -/
def secondLoop : ℝ × ℝ → Opens.interior twicePuncturedDisc × ℝ :=
  verticalBand (fun t => toDisc !₂[2 + 5 / 4 * cos (angle t), 5 / 4 * sin (angle t)])
    (fun _ => 0) (1 / 4)

/-- The loop `y` around both holes, as a framed knot in the thickened disc: the knot with the
vertical framing, at the height `0`, over the circle of radius `15 / 4` about the centre of the
disc, which runs between the two holes and the outer boundary circle.  The circle is run through
once, counterclockwise, as the first parameter goes from `0` to `1`.

See more: le-roots-of-unity p.11
Convention: the closed curve is recorded as the vertically framed knot `verticalBand _ _ (1 / 4)`, of period `1`, over a circle in the interior of the disc, where `toDisc` is the identity; the radius `15 / 4`, the direction of travel and the height `0` are choices within the isotopy class. -/
def outerLoop : ℝ × ℝ → Opens.interior twicePuncturedDisc × ℝ :=
  verticalBand (fun t => toDisc !₂[15 / 4 * cos (angle t), 15 / 4 * sin (angle t)])
    (fun _ => 0) (1 / 4)

/-- The figure-eight curve in the interior of the twice-punctured disc, of period `1`: the point
of parameter `t` is `(10 / 3 sin 2πt, 10 / 3 sin 2πt cos 2πt)`.  It passes through the centre of
the disc at `t = 0`, in the direction `(1, 1)`, and at `t = 1 / 2`, in the direction `(-1, 1)`,
and has no other double point; its lobe `0 < t < 1 / 2` goes around the second hole, to the
right of the centre, and its other lobe around the first hole, to the left. -/
def eightCurve (t : ℝ) : Opens.interior twicePuncturedDisc :=
  toDisc !₂[10 / 3 * sin (angle t), 10 / 3 * sin (angle t) * cos (angle t)]

/-- The knot `γ` in the thickened disc over the figure-eight curve: the knot with the vertical
framing over `eightCurve`, at the height `cos 2πt` over the point of parameter `t`.  At the
double point the branch `t = 0`, of direction `(1, 1)`, is at height `1` and the branch
`t = 1 / 2`, of direction `(-1, 1)`, at height `-1`: the branch that rises from the lower left to
the upper right passes over the other one, a positive crossing.  The smoothing with coefficient
`A` in the skein relation is then the one that respects the direction of travel: it cuts the
curve into its two lobes, one around each hole, and the other smoothing gives one loop around
both holes, so that `γ = A⁻¹ y + A x₁ x₂` in the skein algebra.  This is the crossing of Lê's `γ`: in the proof of his Lemma 6.8 the smoothings
with the factor `t` give the powers of `x₁ x₂`, and his formula (19) for `N = 1` reads
`γ = ξ⁻¹ y + ξ x₁ x₂`.

See more: le-roots-of-unity p.12
See more: le-roots-of-unity p.16
See more: bonahon-wong-representations-I p.9
Convention: the diagram is recorded as the vertically framed knot `verticalBand _ _ (1 / 4)`, of period `1`, over a curve in the interior of the disc, where `toDisc` is the identity; the crossing is the one whose `A`-smoothing cuts the curve into its lobes, as (19) asks for `N = 1`: `γ = ξ⁻¹ y + ξ x₁ x₂`. -/
def eightLoop : ℝ × ℝ → Opens.interior twicePuncturedDisc × ℝ :=
  verticalBand eightCurve (fun t => cos (angle t)) (1 / 4)

/-- The knot `γ̄` in the thickened disc over the figure-eight curve, with the diagram of
`eightLoop` except for the crossing: the knot with the vertical framing over the figure-eight curve `eightCurve`,
at the height `-cos 2πt` over the point of parameter `t`.  At the double point the branch
`t = 1 / 2`, of direction `(-1, 1)`, is at height `1` and the branch `t = 0`, of direction
`(1, 1)`, at height `-1`: the branch that rises from the lower right to the upper left passes
over the other one, a negative crossing.  The smoothing with coefficient `A` in the skein
relation is then the one that does not respect the direction of travel: it joins the two lobes
into one loop around both holes, and the other smoothing gives the two lobes, one around each
hole, so that `γ̄ = A y + A⁻¹ x₁ x₂` in the skein algebra.  This is the crossing of Lê's `γ̄`: his formula (20) for `N = 1` reads
`γ̄ = ξ y + ξ⁻¹ x₁ x₂`.

See more: le-roots-of-unity p.12
See more: le-roots-of-unity p.16
See more: bonahon-wong-representations-I p.9
Convention: the diagram is recorded as the vertically framed knot `verticalBand _ _ (1 / 4)`, of period `1`, over a curve in the interior of the disc, where `toDisc` is the identity; the crossing is the one whose `A`-smoothing joins the lobes into one loop, as (20) asks for `N = 1`: `γ̄ = ξ y + ξ⁻¹ x₁ x₂`. -/
def eightLoopBar : ℝ × ℝ → Opens.interior twicePuncturedDisc × ℝ :=
  verticalBand eightCurve (fun t => -cos (angle t)) (1 / 4)

end Skein.TwicePuncturedDisc
