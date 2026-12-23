/-
Tangles in Morse position with respect to the height.
-/
import Canon.Tangle.Basic

/-!
# Morse tangles

For a tangle in its box the height is the third coordinate `z`.  The tangle is a Morse tangle when
the height restricted to each of its components, the arcs and the circles, has only
non-degenerate critical points.  Two critical points may be at the same height.

## Main definitions

* `TangleB.arcHeight T i`, `TangleB.circleHeight T j`: the height along the `i`-th arc and along the
  `j`-th circle of `T`, real functions of the parameter.
* `TangleB.IsMorse T`: the tangle `T` is a Morse tangle.
-/

open Set

namespace TangleB

variable {a c : ℕ}

/-- The height along the `i`-th arc of a tangle: the third coordinate of the point of parameter
`s`, as a real function of `s`. -/
def arcHeight (T : TangleB a c) (i : Fin a) (s : ℝ) : ℝ :=
  (T.arc i s).2.2

/-- The height along the `j`-th circle of a tangle: the third coordinate of the point of
parameter `s`, as a real function of `s`, of period `1`. -/
def circleHeight (T : TangleB a c) (j : Fin c) (s : ℝ) : ℝ :=
  (T.circle j s).2.2

/-- A tangle is a Morse tangle when the height, restricted to the tangle, has only non-degenerate
critical points: at every point of every arc and of every circle where the derivative of the
height along the component vanishes, its second derivative does not.  Critical values are allowed
to coincide.

See more: cdm-vassiliev-book p.228
Convention: the height is the coordinate `z` of the box; the points of an arc are those of parameter `0 ≤ s ≤ 1`, both ends included, so a critical point at an end of an arc is allowed when it is non-degenerate; critical values may coincide (Morse, not strict Morse). -/
def IsMorse (T : TangleB a c) : Prop :=
  (∀ i, ∀ s ∈ Icc (0 : ℝ) 1,
      deriv (T.arcHeight i) s = 0 → deriv (deriv (T.arcHeight i)) s ≠ 0) ∧
    ∀ j s, deriv (T.circleHeight j) s = 0 → deriv (deriv (T.circleHeight j)) s ≠ 0

end TangleB
