import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# The exchange of two points of the plane

A braid is a motion of distinct points of the plane `ℂ`. The simplest one exchanges two of the
points by a half turn about their midpoint. For neighbouring points of a line this is a generator
of the braid group or its inverse, according to the sense of the turn.

## Main definitions

* `Published2.Braid.exchange z i j ε`: the motion of the points.
-/

noncomputable section

namespace Published2.Braid

variable {N : ℕ}

/-- The **exchange of two points** of the plane: the points `z i` and `z j` interchange their places
by a half turn about their midpoint, and the other points stand still. The position of the point
`k` at the time `t`, which runs from `0` to `1`, is `exchange z i j ε t k`.

See more: rolfsen-tutorial-braid-groups p.3
Convention: the turn is counterclockwise for `ε = 1` and clockwise for `ε = -1`; the two points need not be neighbours, and the points need not lie on a line. -/
def exchange (z : Fin N → ℂ) (i j : Fin N) (ε : ℤˣ) (t : ℝ) (k : Fin N) : ℂ :=
  if k = i ∨ k = j then
    (z i + z j) / 2 + Complex.exp (ε * t * Real.pi * Complex.I) * (z k - (z i + z j) / 2)
  else z k

end Published2.Braid

end
