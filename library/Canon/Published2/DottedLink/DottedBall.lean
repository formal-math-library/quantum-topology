/-
Discs of the sphere pushed into the ball, and the ball without them.
-/
import Mathlib.Analysis.Complex.Basic

/-!
# The ball without the discs of dotted circles

In the dotted circle notation a circle with a dot in the 3-sphere stands for a 1-handle of a
handlebody with the 4-ball as 0-handle. The circle bounds a disc in the sphere, the interior of this
disc is pushed into the ball, and a neighbourhood of the pushed disc is removed.

## Main definitions

* `pushedDisc r Δ`: the disc `Δ` of the unit sphere, pushed into the ball.
* `dottedBall r d Δ`: the open unit ball without the pushed discs `Δ i` for `i` in `d`.
-/

open Metric Set

namespace Published2.DottedLink

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {ι : Type*}

/-- The disc `Δ` of the unit sphere with its interior **pushed into the ball**. The boundary circle
stays on the sphere. From it a collar leads straight inwards as far as the sphere of radius `r`, and
there a copy of the disc closes the collar.

See more: beke-hayden-tour-dimension-four p.8
Convention: `Δ` is parametrised by the closed unit disc of `ℂ`, and `0 < r < 1`; the pushed disc has a corner along its inner circle; the dimension of the ball may be any one. -/
def pushedDisc (r : ℝ) (Δ : ℂ → sphere (0 : E) 1) : Set E :=
  (fun q : ℝ × ℂ => q.1 • (Δ q.2 : E)) '' (Icc r 1 ×ˢ sphere 0 1 ∪ {r} ×ˢ closedBall 0 1)

/-- The **dotted ball**: the open unit ball without the pushed discs `Δ i` of the circles with a
dot, those with `i` in `d`. For disjoint spanning discs of an unlink in the 3-sphere it is the
interior of the 4-ball with one 1-handle for each dot.

See more: bbrp-algebraic-presentation-4 p.37
Convention: the discs themselves are removed from the open ball, not open neighbourhoods of them from the closed one; this gives the interior of the handlebody. -/
def dottedBall (r : ℝ) (d : Set ι) (Δ : ι → ℂ → sphere (0 : E) 1) : Set E :=
  ball 0 1 \ ⋃ i ∈ d, pushedDisc r (Δ i)

end Published2.DottedLink
