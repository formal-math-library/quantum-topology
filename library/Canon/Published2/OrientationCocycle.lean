/-
The orientation cocycle of the real projective line.
-/
import Canon.FockGoncharov.HigherTeichmuller.Positive

/-!
# The orientation cocycle

## Main definition

* `Published2.orientationCocycle x y z`: the sense in which three points of the real projective line
  follow each other.
-/

open scoped LinearAlgebra.Projectivization

namespace Published2

open scoped Classical in
/-- The **orientation cocycle** of the real projective line, which is a circle.  Its value at three
points `x`, `y`, `z` is `1` if they are distinct and one meets them in this order when one runs once
round the line in the positive sense, `-1` if they are distinct and one meets them in this order in
the negative sense, and `0` if two of them are equal.

See more: standard textbooks
Convention: the positive sense is that of the boundary of the upper half-plane, in which the affine coordinate `x₀/x₁` increases. -/
noncomputable def orientationCocycle (x y z : ℙ ℝ (Fin 2 → ℝ)) : ℤ :=
  if FockGoncharov.IsInPositiveOrder ![x, y, z] then 1
  else if FockGoncharov.IsInPositiveOrder ![z, y, x] then -1
  else 0

end Published2
