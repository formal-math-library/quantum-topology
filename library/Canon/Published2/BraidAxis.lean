/-
Closed braids with full twists about their axis, and the link formed with the axis.
-/
import Canon.Knot.Basic
import Canon.Published2.SphereClosedBraid
import Mathlib.Analysis.Complex.Circle
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Closed braids together with their axis

A closed braid in the 3-sphere winds around its axis, the circle `z₁ = 0` of the unit sphere of
`ℂ²`. Full twists of all strands together can be added to it, and the axis can be added to it as a
further component.

## Main definitions

* `Published2.BraidAxis.twistedClosure k X`: the closure of the geometric braid `X` with `k` full
  twists added.
* `Published2.BraidAxis.IsAxisWithClosure k X L`: the oriented link `L` consists of the axis and of
  this closed braid.
-/

open Published2.SphereClosedBraid
open scoped Manifold Real

namespace Published2.BraidAxis

/-- The closure, in the 3-sphere, of a geometric braid `X` in `ℂ × [0, 1]` with **`k` full twists**
added: the closed braid of `X` after the slice of `X` at the time `t` has been turned about the
origin by the angle `2πkt`.  For a braid `β` this is the closure of `β Δ ^ (2k)`, where the half
twist `Δ` turns all strands together.

See more: kalman-meridian-twisting-closed p.2
Convention: the twists are spread evenly over the braid; for `k > 0` they are positive, that is, counterclockwise as time increases; the axis of the closed braid is `z₁ = 0`. -/
noncomputable def twistedClosure (k : ℤ) (X : Set (ℂ × unitInterval)) :
    Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  closedBraid ((fun p => (Circle.exp (2 * π * k * p.2) * p.1, p.2)) '' X)

/-- The oriented link `L` of the 3-sphere consists of **the braid axis together with the closed
braid** of a geometric braid `X` to which `k` full twists have been added.  One component, in either
direction, is the axis `z₁ = 0`.  The other components make up the closed braid, and they run along
its strands: the argument of `z₁` increases along them.

See more: aenv-topological-strings-d p.51; birman-brendle-braids-survey p.12 -/
def IsAxisWithClosure (k : ℤ) (X : Set (ℂ × unitInterval)) {m : ℕ}
    (L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m) : Prop :=
  ∃ a : Fin m, Set.range (L a) = {x | x.1 0 = 0 ∧ x.1 1 = 0} ∧
    (⋃ i ≠ a, Set.range (L i)) = twistedClosure k X ∧
    ∀ i ≠ a, ∃ θ : ℝ → ℝ, StrictMono θ ∧ ∀ s, ∃ r > 0,
      (L i s).1 0 = r * Real.cos (θ s) ∧ (L i s).1 1 = r * Real.sin (θ s)

end Published2.BraidAxis
