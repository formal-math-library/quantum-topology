/-
The number of maxima of the height on a knot.
-/
import Canon.Knot.BridgeNumber

/-!
# The number of maxima of the height

Going once round a knot in `ℝ³`, one passes a number of local maxima of the height.  Minimised over
an isotopy class, this number is the bridge number.

## Main definition

* `Published3.numHeightMaxima K`: the number of local maxima of the height on the knot `K`.
-/

open scoped Manifold

namespace Published3

/-- The **number of maxima** of the height on a knot `K` in `ℝ³`: the number of points of the knot
at which the height along the knot has a local maximum. It is finite if the height is a Morse
function on the knot.

See more: scharlemann-thin-position p.5
See more: schultens-additivity-bridge p.1
Convention: the height is the third coordinate; the value is `⊤` if there are infinitely many maxima, as on a horizontal circle, every point of which is one. -/
noncomputable def numHeightMaxima
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) : ℕ∞ :=
  (Knot.heightMaxima K).encard

end Published3
