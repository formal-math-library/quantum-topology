/-
Framed arcs and knots with vertical framing over curves of a surface.
-/
import Canon.Skein.BoundaryTangle
import Canon.Skein.VerticalBand

/-!
# Vertical arcs and vertical knots in a thickened surface

The simplest boundary tangles in a thickened surface `S × ℝ` consist of a single arc whose
framing is vertical everywhere and whose projection to `S` is an embedded arc.  In the band
picture of `Skein.IsTangleParam` such an arc is a rectangle made of vertical segments, one over
each point of the embedded arc.  These are the elementary skeins on which the quantum trace of
Bonahon and Wong is prescribed.

The closed analogue is a knot with vertical framing whose projection to `S` is an immersed closed
curve: the curve is lifted to `S × ℝ` by a height function that separates its strands at the
double points, and the band is made of vertical segments.  The classical trace functions are
attached to such knots.

## Main definitions

* `Skein.StatedSurfaceTangle.IsVerticalArc T p₁ p₂ ε₁ ε₂`: the stated tangle `T` of the
  thickened surface is a single vertically framed arc over an embedded arc of `S`, running from
  the end point `p₁`, with state `ε₁`, to the end point `p₂`, with state `ε₂`.
* `Skein.StatedSurfaceTangle.IsVerticalKnot T γ`: the stated tangle `T` of the thickened surface
  is a single vertically framed closed curve whose projection to `S` is the closed curve `γ`.
* `Skein.StatedTangle.IsVerticalArc`, `Skein.StatedTangle.IsVerticalKnot`: the same conditions
  for boundary tangles with any end locus and any labels; the two notions above are these, read
  for the boundary of the surface and the two signs.
-/

open Set
open scoped ContDiff

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  {X : Set S} {L : Type*}

/-- The stated boundary tangle `T`, with any end locus `X` and any labels, is a vertical arc
from `p₁` to `p₂` with labels `ε₁`, `ε₂`: it is the tangle of a single rectangle
`a '' ([0, 1] × [-1, 1])`, every cross segment `s ↦ a (t, s)` of which lies over a single point
of `S` with its height increasing with `s`, the projection `t ↦ (a (t, 0)).1` being injective on
`[0, 1]`; the arc `t ↦ a (t, 0)` starts at `p₁`, where the label is `ε₁`, and finishes at `p₂`,
where the label is `ε₂`.  For the stated tangles of a surface this is
`Skein.StatedSurfaceTangle.IsVerticalArc`. -/
def StatedTangle.IsVerticalArc (T : StatedTangle I X L) (p₁ p₂ : S × ℝ) (ε₁ ε₂ : L) : Prop :=
  ∃ a : ℝ × ℝ → S × ℝ,
    IsTangleParam I X (fun i : Fin 0 => i.elim0) (fun _ : Fin 1 => a) ∧
    T.1 = (bandSystemSet (fun i : Fin 0 => i.elim0) (fun _ : Fin 1 => a),
      bandEnds (fun _ : Fin 1 => a) (fun _ b => bif b then ε₂ else ε₁)) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (-1 : ℝ) 1, (a (t, s)).1 = (a (t, 0)).1) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, StrictMonoOn (fun s => (a (t, s)).2) (Icc (-1) 1)) ∧
    InjOn (fun t => (a (t, 0)).1) (Icc 0 1) ∧
    a (0, 0) = p₁ ∧ a (1, 0) = p₂

/-- The stated boundary tangle `T`, with any end locus `X` and any labels, is a vertical knot
over the closed curve `γ` of `S`: it has no ends, and for some height function `h` and some
half-width `r` it is swept out by the vertical band
`Skein.verticalBand γ h r : (t, s) ↦ (γ t, h t + r * s)`, which alone parametrises a boundary
tangle.  For the stated tangles of a surface this is `Skein.StatedSurfaceTangle.IsVerticalKnot`.
-/
def StatedTangle.IsVerticalKnot (T : StatedTangle I X L) (γ : ℝ → S) : Prop :=
  ∃ (h : ℝ → ℝ) (r : ℝ),
    IsTangleParam I X (fun _ : Fin 1 => verticalBand γ h r) (fun j : Fin 0 => j.elim0) ∧
    T.1.1 = bandSet (fun _ : Fin 1 => verticalBand γ h r) ∧ ∀ l, T.1.2 l = ∅

section Surface

variable [IsManifold I ∞ S]

/-- The stated tangle `T` of the thickened surface `S × ℝ` is a *vertical arc* from `p₁` to `p₂`
with states `ε₁`, `ε₂`: it has a single component, a rectangle `a '' ([0, 1] × [-1, 1])` without
closed components, such that

* the framing is vertical and points upwards everywhere: every cross segment `s ↦ a (t, s)` lies
  over a single point of `S` and its height increases with `s`;
* the projection `t ↦ (a (t, 0)).1` of the arc to `S` is injective on `[0, 1]`, so the tangle
  projects to one embedded arc of `S`;
* the arc `t ↦ a (t, 0)` starts at the end point `p₁`, where the state is `ε₁`, and finishes at
  the end point `p₂`, where the state is `ε₂`.

The heights of the two end points are `p₁.2` and `p₂.2`, and they lie over the points `p₁.1` and
`p₂.1` of the boundary of `S`.

See more: bonahon-wong-quantum-traces p.14
See more: bonahon-wong-quantum-traces p.15
Convention: the arc itself is the middle curve `s = 0` of its band, and an end point is the middle point of the vertical segment that ends the band. -/
def StatedSurfaceTangle.IsVerticalArc (T : StatedSurfaceTangle I S) (p₁ p₂ : S × ℝ)
    (ε₁ ε₂ : ℤˣ) : Prop :=
  StatedTangle.IsVerticalArc T p₁ p₂ ε₁ ε₂

/-- The stated tangle `T` of the thickened surface `S × ℝ` is a *vertical knot over the closed
curve `γ`* of the surface `S`: a knot with vertical framing whose projection to `S` is `γ`.  That
is, `T` has no ends, and for some height function `h` and some half-width `r` it is swept out by
the vertical band `Skein.verticalBand γ h r : (t, s) ↦ (γ t, h t + r * s)`, which alone
parametrises a boundary tangle: a single closed component, an embedded closed annulus made of
vertical segments.  So the curve `t ↦ (γ t, h t)` is a knot in the interior of `S × ℝ`, run
through once as `t` runs over an interval of length `1`; its projection `γ` is a smooth immersed
closed curve of period `1`, and the heights `h` keep apart the strands that pass over a double
point of `γ`.

See more: bonahon-wong-quantum-traces p.13
See more: bonahon-wong-quantum-traces p.5
Convention: the closed curve is a map of the line of period `1`; the height function that removes its double points and the width of the band are not recorded, any of them will do. -/
def StatedSurfaceTangle.IsVerticalKnot (T : StatedSurfaceTangle I S) (γ : ℝ → S) : Prop :=
  StatedTangle.IsVerticalKnot T γ

end Surface

end Skein
