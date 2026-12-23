/-
Caps beside strands.
-/
import Canon.Published3.Tangle.Oriented
import Canon.Tangle.Diagram

/-!
# Caps beside strands

A tangle diagram that is scanned from top to bottom falls into strips with one cap, one cup or one
crossing each, all other strands passing from one side of the strip to the other.  This file
describes the strips with a cap, as tangles in space.

## Main definitions

* `Published3.OrientedTangle.IsCap i T`: the tangle `T` is a cap at the places `i` and `i + 1`.
-/

namespace Published3.OrientedTangle

open Set

variable {n : ℕ}

/-- The tangle `T`, with `n + 2` end points in the bottom plane and `n` in the top plane, is a
**cap** at the places `i` and `i + 1`, the generator `g` with these places among the tangles with
`n + 2` strands: its diagram has no crossings, one arc joins the points `i` and `i + 1` of the
bottom plane, and all other arcs run from one plane to the other without turning back.

See more: cautis-kamnitzer-knot-homology-derived p.15
Convention: places are counted from `1`; the strands may have any directions and the arc of the cap any shape without crossings, and all these tangles are isotopic up to directions. -/
def IsCap (i : ℕ) (T : OrientedTangle (n + 2) n) : Prop :=
  T.tangle.HasGenericProjection ∧ T.tangle.crossings = ∅ ∧ T.circles = 0 ∧
    ∃ c : Fin T.arcs,
      ({T.tangle.arc c 0, T.tangle.arc c 1} : Set (ℝ × ℝ × ℝ)) =
        {((i : ℝ), 0, 0), ((i : ℝ) + 1, 0, 0)} ∧
      ∀ k ≠ c, ∀ t ∈ Icc (0 : ℝ) 1, (deriv (T.tangle.arc k) t).2.2 ≠ 0

end Published3.OrientedTangle
