import Mathlib.Analysis.Normed.Group.Basic

/-!
# The cocore of a handle

A handle of dimension `d` and index `i` is a copy of the product `Bⁱ × Bᵈ⁻ⁱ` of two balls, attached
to a manifold along `Sⁱ⁻¹ × Bᵈ⁻ⁱ`. The ball across it, through its centre, is its cocore.

## Main definitions

* `Published2.Handle.cocore φ r`: the cocore of the handle parametrised by `φ`, whose second ball
  has the radius `r`.
-/

open Metric

namespace Published2.Handle

variable {E F X : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]

/-- The **cocore** of a handle: the image of the ball `{0} × Bᵈ⁻ⁱ` under the parametrisation `φ` of
the handle by `Bⁱ × Bᵈ⁻ⁱ`.

See more: piergallini-bobtcheva-four-dimensional-2 p.22
See more: beke-hayden-tour-dimension-four p.2
Convention: the balls are closed balls round the origins of `E` and `F`, of dimensions `i` and `d - i`; the second one has the radius `r`, which is `1` in the sources. The parametrisation may be defined on all of `E × F`, as when the handle has a collar. -/
def cocore (φ : E × F → X) (r : ℝ) : Set X :=
  φ '' ({0} ×ˢ closedBall 0 r)

end Published2.Handle
