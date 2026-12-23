/-
Plumbing of two thickened annuli in a 3-manifold.
-/
import Canon.Knot.Tube

/-!
# Plumbed tubes

An annulus is a bundle of intervals, its fibres, over a circle, its core.  Two annuli are plumbed
when they meet in a square on which core and fibre change places: the fibres of either annulus run
along the core of the other one.

A tubular neighbourhood `T` of a knot in a 3-manifold, given with its parametrization by `S¹ × ℂ`,
is a thickened annulus.  The annulus consists of the points `T (t, x)` with `x` real, its fibres are
the intervals `t = const`, and it is thickened in the direction of the imaginary axis.

## Main definitions

* `Published2.PlumbedTubes.IsPlumbed T T'`: the thickened annuli `T` and `T'` are plumbed.
-/

open scoped Manifold ContDiff Topology

namespace Published2.PlumbedTubes

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {K K' : Knot.Link (𝓡 3) M 1}

/-- The tubular neighbourhoods `T` and `T'` of the knots `K` and `K'` are **plumbed**: the knots
have exactly one common point, and near this point the two parametrizations differ by an exchange of
the coordinate along the core and the first coordinate of the normal plane,

`T (s + t, x + i y) = T' (s' + a x, b t + i c y)` for all small `t`, `x` and `y`.

Here `s` and `s'` are the parameters of the common point on the two knots, and `a`, `b` and `c` are
nonzero real numbers, the scales of the coordinates.  For `y = 0` this says that the annuli around
the two knots are plumbed, and the second normal coordinate, which thickens them, is kept.

See more: standard textbooks
Convention: the plumbing of two interval bundles over circles, inside a 3-manifold and with a thickening; the coordinates may be scaled and reversed, so that both signs of a plumbing are allowed. -/
def IsPlumbed (T : Knot.Tube K) (T' : Knot.Tube K') : Prop :=
  ∃ s s' : ℝ, K.carrier ∩ K'.carrier = {K 0 s} ∧ ∃ a b c : ℝˣ, ∀ᶠ p : ℝ × ℂ in 𝓝 0,
    T 0 (s + p.1, p.2) = T' 0 (s' + a * p.2.re, ⟨b * p.1, c * p.2.im⟩)

end Published2.PlumbedTubes
