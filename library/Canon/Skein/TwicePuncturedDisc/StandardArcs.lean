/-
The standard arcs of the twice-punctured disc.
-/
import Canon.Skein.TwicePuncturedDisc

/-!
# The standard arcs of the twice-punctured disc

The coordinate axes meet the twice-punctured disc in four arcs.  The horizontal axis meets it in
three arcs: one between the outer circle and the left hole, one between the two holes and one
between the right hole and the outer circle.  The vertical axis meets it in a single arc, a
diameter of the outer circle.  Lê names these arcs `α₁`, `α₀`, `α₂` and `α₃`.

## Main definitions

* `Skein.TwicePuncturedDisc.standardArc`: the arcs `α₀`, `α₁`, `α₂`, `α₃` of the twice-punctured
  disc.
-/

namespace Skein.TwicePuncturedDisc

/-- The standard arcs `α₀`, `α₁`, `α₂`, `α₃` of the twice-punctured disc `Skein.twicePuncturedDisc`,
the closed disc of radius `4` about the origin of the plane without the open discs of radius `1`
about `(-2, 0)` and `(2, 0)`.  The arcs `α₁`, `α₀`, `α₂` are the three parts of the disc on the
horizontal axis, in the order of increasing first coordinate: `α₁` consists of the points of the
disc on that axis with first coordinate at most `-3`, to the left of the left hole, `α₀` of those
with first coordinate between `-1` and `1`, between the two holes, and `α₂` of those with first
coordinate at least `3`, to the right of the right hole.  The arc `α₃` consists of the points of
the disc on the vertical axis.

See more: le-roots-of-unity p.10
Convention: the plane is `EuclideanSpace ℝ (Fin 2)`, with `p 0` the horizontal and `p 1` the vertical coordinate of a point `p`, and the arc `α_i` is `standardArc i` for `i : Fin 4`. -/
def standardArc : Fin 4 → Set (EuclideanSpace ℝ (Fin 2))
  | 0 => {p | p ∈ twicePuncturedDisc ∧ p 1 = 0 ∧ -1 ≤ p 0 ∧ p 0 ≤ 1}
  | 1 => {p | p ∈ twicePuncturedDisc ∧ p 1 = 0 ∧ p 0 ≤ -3}
  | 2 => {p | p ∈ twicePuncturedDisc ∧ p 1 = 0 ∧ 3 ≤ p 0}
  | 3 => {p | p ∈ twicePuncturedDisc ∧ p 0 = 0}

end Skein.TwicePuncturedDisc
