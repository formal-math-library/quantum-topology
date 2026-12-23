/-
The identity tangles: straight strands from the inputs to the outputs.
-/
import Canon.Skein.BoundaryTangle
import Mathlib.Geometry.Manifold.Instances.Icc

/-!
# Identity tangles

Framed tangles lie between two planes, the level `0` with the inputs and the level `1` with the
outputs.  They are composed by placing one behind the other and joining the outputs of the first one
to the inputs of the second one.  For this composition the identity of `n` points is the isotopy
class of `n` straight strands.

A point `((t, y), h)` of `([0, 1] × ℝ) × ℝ` has the level `t`, the place `y` and the height `h`.
The ends of a tangle at one level have distinct heights, which order them, and the framing at the
ends is vertical.

## Main definitions

* `Published5.LevelTangle`: framed tangles between the levels `0` and `1`.
* `Published5.IsStraightTangle n T`: the tangle `T` consists of `n` straight strands.
* `Published5.IsIdentityTangle n t`: the isotopy class `t` is the identity tangle with `n` strands.
-/

open Set Skein
open scoped Manifold

namespace Published5

/-- The type of framed tangles with inputs at the level `0` and outputs at the level `1`. -/
abbrev LevelTangle : Type :=
  MarkedTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ))

/-- The type of isotopy classes of framed tangles with inputs at the level `0` and outputs at the
level `1`. -/
abbrev LevelTangle.Class : Type :=
  StatedTangle.Class ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) Unit

/-- The tangle `T` consists of `n` *straight strands*, and of nothing else.  The `j`-th strand runs
across all levels at the constant place `y j` and at the constant height `h j`, and has the vertical
framing: its band is made of the vertical segments of length `2 * r` about its points.  The heights
of two strands differ by more than `2 * r`, so the bands are at distinct heights. -/
def IsStraightTangle (n : ℕ) (T : LevelTangle) : Prop :=
  ∃ (y h : Fin n → ℝ) (r : ℝ), 0 < r ∧ (∀ i j, i ≠ j → 2 * r < |h i - h j|) ∧
    T.1.1 = {q | ∃ j, q.1.2 = y j ∧ |q.2 - h j| ≤ r}

/-- The isotopy class `t` of framed tangles is **the identity tangle** with `n` strands: it is
represented by `n` straight strands from the inputs to the outputs, and by no closed curves.

See more: egno-tensor-categories p.46
See more: bonahon-wong-quantum-traces p.18
See more: egno-tensor-categories p.233
Convention: tangles are framed and not oriented; the ends at one level have distinct heights, which order them, and their places are free; strands run from left to right, the level being the first coordinate, and the framing at the ends is vertical. -/
def IsIdentityTangle (n : ℕ) (t : LevelTangle.Class) : Prop :=
  ∃ T : LevelTangle, IsStraightTangle n T ∧ Quot.mk _ T = t

end Published5
