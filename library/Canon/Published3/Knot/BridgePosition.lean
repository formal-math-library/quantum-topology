/-
Knots of Euclidean 3-space in bridge position, after Scharlemann, Thin position in the theory of
classical knots, Section 1.
-/
import Canon.Published3.Knot.MorseMaxima

/-!
# Bridge position

A knot is in bridge position when a horizontal plane separates the maxima of the height from its
minima.  The plane cuts the knot into arcs with one maximum each, the bridges, and arcs with one
minimum each.

## Main definition

* `Published3.IsBridgePosition K n c`: the knot `K` is in bridge position with `n` bridges, and the
  horizontal plane at the height `c` is a dividing plane.
-/

open scoped Manifold

namespace Published3

/-- The knot `K` of `ℝ³` is in **bridge position**, with `n` bridges, and the horizontal plane at
the height `c` is a **dividing plane** for it: the height is a Morse function with `n` maxima on the
knot, and the plane has all these maxima above it and all the minima below it.

See more: scharlemann-thin-position p.5
Convention: the height is the third coordinate of `ℝ³`; critical values may coincide. -/
def IsBridgePosition
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) (n : ℕ) (c : ℝ) :
    Prop :=
  IsMorseWithMaxima K n ∧ (∀ t, IsLocalMax (K.height 0) t → c < K.height 0 t) ∧
    ∀ t, IsLocalMin (K.height 0) t → K.height 0 t < c

end Published3
