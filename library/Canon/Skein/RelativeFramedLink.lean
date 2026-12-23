/-
Relative framed links of a marked surface.
-/
import Canon.Manifold.PointsInward
import Canon.Skein.BoundaryTangle
import Mathlib.Topology.VectorBundle.Riemannian

/-!
# Relative framed links of a marked surface

A marked surface is a surface `S` together with a finite set `P` of points of its boundary.  A
relative framed link of `(S, P)` is a compact framed one-dimensional submanifold of the thickened
surface `S × [-1, 1]` whose end points are the points of `P`, placed at height `0`.  It meets the
boundary of the thickened surface only there and at a right angle, and its framing is vertical at
the end points: there it points upwards, in the positive direction of `[-1, 1]`.

The thickened surface is seen inside `S × ℝ`; the height of the point `(z, h)` is `h`.  Framed
curves are presented by bands, as for boundary tangles: a closed component is an embedded annulus,
a component with end points is an embedded rectangle, and the link is recorded by the set of points
of its bands.  Right angles need a metric: they are measured in a Riemannian metric `g` on `S`,
and in the product of `g` with the standard metric of the line on the thickened surface.

## Main definitions

* `Skein.centreVelocity I a t`: the velocity of the centre line of the rectangle `a` at the time
  `t`.
* `Skein.IsRelativeFramedLinkParam I g P c a`: the maps `c i` and `a j` parametrise the bands of a
  relative framed link of `(S, P)`.
* `Skein.IsRelativeFramedLink I g P X`: the set `X` is a relative framed link of `(S, P)`.
-/

open scoped Manifold ContDiff
open Set

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {S : Type*} [TopologicalSpace S] [ChartedSpace H S]

/-- The velocity at the time `t` of the centre line `t ↦ a (t, 0)` of a rectangle
`a : ℝ × ℝ → S × ℝ` in the thickened surface: the differential of `a` at the point `(t, 0)`,
taken within the rectangle `[0, 1] × [-1, 1]`, applied to the vector `(1, 0)`.  It is a pair: a
tangent vector of `S` at the point under `a (t, 0)`, and a real number, the rate of change of the
height. -/
noncomputable def centreVelocity (a : ℝ × ℝ → S × ℝ) (t : ℝ) : TangentSpace I (a (t, 0)).1 × ℝ :=
  mfderivWithin 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) a bandRect (t, 0) ((1, 0) : ℝ × ℝ)

/-- The maps `c i` (`i < n`) and `a j` (`j < m`) from the plane to `S × ℝ` parametrise the bands
of a *relative framed link* of the marked surface `(S, P)`, for the metric `g` on `S`.  The first
variable `t` runs along a component and the second variable `s ∈ [-1, 1]` across its band; the
centre line of a band is the curve `s = 0`.

* The maps parametrise a system of pairwise disjoint bands, as in `Skein.IsBandSystem`: the `c i`
  give embedded closed annuli in the interior of `S × ℝ`, the `a j` give embedded rectangles
  `[0, 1] × [-1, 1]` meeting the boundary of `S × ℝ` exactly in their two ends `t = 0` and
  `t = 1`.
* Every point of the bands has a height of absolute value less than `1`: the bands lie in the
  thickened surface `S × [-1, 1]` and do not touch its top and bottom.
* Each end of a rectangle is a vertical segment, run through upwards as `s` increases: all its
  points lie over one point of `S`, and their height increases with `s`.  The framing, which
  points across the band in the direction of increasing `s`, is vertical and upward at the end
  points.
* The end points of the centre lines are exactly the points `(p, 0)` with `p` in `P`.
* At each end point the centre line is perpendicular to the boundary of the thickened surface:
  its velocity `(v, λ)` satisfies `g (v, w) + λ μ = 0` for every vector `w` tangent to the
  boundary of `S` there and every real number `μ`, the pairs `(w, μ)` being the vectors tangent
  to the boundary of `S × ℝ`. -/
def IsRelativeFramedLinkParam (g : Bundle.RiemannianMetric fun x : S => TangentSpace I x)
    (P : Set S) {n m : ℕ} (c : Fin n → ℝ × ℝ → S × ℝ) (a : Fin m → ℝ × ℝ → S × ℝ) : Prop :=
  IsBandSystem (I.prod 𝓘(ℝ, ℝ)) c a ∧
  (∀ q ∈ bandSystemSet c a, |q.2| < 1) ∧
  (∀ j, ∀ t ∈ ({0, 1} : Set ℝ), (∀ s ∈ Icc (-1 : ℝ) 1, (a j (t, s)).1 = (a j (t, 0)).1) ∧
    StrictMonoOn (fun s => (a j (t, s)).2) (Icc (-1) 1)) ∧
  {q | ∃ j, ∃ t ∈ ({0, 1} : Set ℝ), a j (t, 0) = q} = (fun p => (p, (0 : ℝ))) '' P ∧
  ∀ j, ∀ t ∈ ({0, 1} : Set ℝ), ∀ w ∈ Manifold.boundaryTangentSpace I (a j (t, 0)).1, ∀ μ : ℝ,
    g.inner (a j (t, 0)).1 (centreVelocity I (a j) t).1 w + (centreVelocity I (a j) t).2 * μ = 0

/-- The subset `X` of `S × ℝ` is a *relative framed link* of the marked surface `(S, P)`: a
compact framed one-dimensional submanifold of the thickened surface `S × [-1, 1]`, given by the
set `X` of points of its bands, whose end points are exactly the points of `P` at height `0`,
which meets the boundary of the thickened surface only at these points and perpendicularly, and
whose framing is vertical there, pointing upwards.

The bands are finitely many pairwise disjoint embedded annuli in the interior and embedded
rectangles meeting the boundary exactly in their two ends; the ends are vertical segments around
the points `(p, 0)`, `p ∈ P`, one for each point of `P`, the direction across a rectangle is
upward at both of its ends, and no band reaches the heights `1` and `-1` (see
`Skein.IsRelativeFramedLinkParam`).  Perpendicularity is that of the centre lines, for
the Riemannian metric `g` on `S` and its product with the standard metric of the line.  The empty
set is a relative framed link when `P` is empty.

See more: le-roots-of-unity p.4
Convention: S × Icc (-1) 1 is in S × ℝ; a framed curve is a band, X the set of points of the bands; a vertical framing points upwards, as the source defines it, at both ends of a band; right angles are those of a Riemannian metric g on S, a parameter; S is any manifold; no X exists if P is infinite or off ∂S. -/
def IsRelativeFramedLink [IsManifold I ∞ S]
    (g : Bundle.RiemannianMetric fun x : S => TangentSpace I x) (P : Set S) (X : Set (S × ℝ)) :
    Prop :=
  ∃ (n m : ℕ) (c : Fin n → ℝ × ℝ → S × ℝ) (a : Fin m → ℝ × ℝ → S × ℝ),
    IsRelativeFramedLinkParam I g P c a ∧ X = bandSystemSet c a

end Skein
