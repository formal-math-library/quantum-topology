/-
The arcs of a link that turn clockwise around the vertical axis.
-/
import Canon.Knot.Basic
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Clockwise arcs

Closed braids about the vertical axis turn counterclockwise around it all the time.  A general link
in `ℝ³` also has arcs that turn the other way.  Alexander's method makes a closed braid from the
link by throwing these arcs, one after the other, over the axis.

## Main definitions

* `Published3.angularMomentum L i t`: the angular momentum `x y' - y x' = r² θ'` about the axis.
* `Published3.IsClockwiseArc L i a b`: between the times `a` and `b` the component `i` runs through
  one of its clockwise arcs.
-/

open scoped Manifold

namespace Published3

variable {m : ℕ}

/-- The angular momentum `x y' - y x'` about the vertical axis of the point `(x, y, z)` that runs
along the component `i` of the link `L`.  In cylindrical coordinates `(r, θ, z)` it is `r² θ'`, so
that off the axis it is positive when the point turns counterclockwise around the axis, seen from
above, and negative when it turns clockwise. -/
noncomputable def angularMomentum (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m) (i : Fin m)
    (t : ℝ) : ℝ :=
  L i t 0 * deriv (L i) t 1 - L i t 1 * deriv (L i) t 0

/-- The component `i` of the link `L` in `ℝ³` runs through a clockwise arc between the times `a` and
`b`: during this time it turns clockwise around the vertical axis, seen from above, and the sense
of rotation changes at both ends, where the angular velocity has a simple zero.  So `[a, b]` cannot
be prolonged.

See more: clay-rolfsen-ordered-groups p.97
Convention: closed braids turn counterclockwise around the axis here and clockwise in the source, so that these are the arcs drawn in bold there; the simple zeros at the ends say that the picture is in general position. -/
def IsClockwiseArc (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m) (i : Fin m) (a b : ℝ) :
    Prop :=
  a < b ∧ (∀ t ∈ Set.Ioo a b, angularMomentum L i t < 0) ∧
    ∀ t ∈ ({a, b} : Set ℝ), angularMomentum L i t = 0 ∧ deriv (angularMomentum L i) t ≠ 0

end Published3
