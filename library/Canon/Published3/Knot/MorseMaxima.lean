/-
Morse knots of Euclidean 3-space with a given number of maxima.
-/
import Canon.Knot.BridgeNumber

/-!
# Morse knots with `n` maxima

A knot put on `n` bridges is one on which the height is a Morse function with `n` maxima.

## Main definitions

* `Published3.IsMorseWithMaxima K n`: the height is a Morse function with exactly `n` maxima on the
  knot `K`.
-/

open scoped Manifold

namespace Published3

/-- The height restricts to a Morse function with exactly `n` maxima on the knot `K` of `ℝ³`: all
its critical points along the knot are non-degenerate, and `n` points of the knot are local maxima
of it.  There are then also `n` minima.

See more: scharlemann-thin-position p.4
See more: scharlemann-thin-position p.5
Convention: the height is the third coordinate of `ℝ³`; the maxima need not lie above all the minima, and critical values may coincide. -/
def IsMorseWithMaxima
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) (n : ℕ) : Prop :=
  K.IsMorse ∧ (Knot.heightMaxima K).encard = n

end Published3
