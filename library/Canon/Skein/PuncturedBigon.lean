/-
The punctured bigon, as a subset of the plane, with its two boundary edges.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The punctured bigon

The bigon of Costantino and Lê is the closed unit disc of the plane without the two points
`(0, -1)` and `(0, 1)` of its boundary circle.  What is left of the circle consists of two open
half circles, the left and the right boundary edge.  A punctured bigon is the bigon without
finitely many points of the open disc, the interior punctures; it keeps the two boundary edges
of the bigon.  Its stated skein algebra carries the geometric Hopf algebra structure of their
Example 4.21.

## Main definitions

* `Skein.IsPuncturedBigon n X eL eR`: the subset `X` of the plane is a punctured bigon with `n`
  interior punctures, and `eL`, `eR` are its left and right boundary edges.
-/

namespace Skein

/-- **The punctured bigon** `Bₙ`.  The subset `X` of the plane is a punctured bigon with `n`
interior punctures, with left boundary edge `eL` and right boundary edge `eR`, when `X` is the
closed unit disc without the two points `(0, -1)` and `(0, 1)` of its boundary circle and
without `n` distinct points of the open unit disc, the interior punctures, while `eL` and `eR`
are the open left half and the open right half of the unit circle, where the first coordinate
is negative and positive.  With no puncture, `X` is the bigon itself; the two edges are those of
the bigon and do not depend on the punctures.

See more: costantino-le-stated-skein p.43
Convention: the surface is a subset of the plane `EuclideanSpace ℝ (Fin 2)`; a puncture is a point removed, and the punctures form a finite set of `n` points; the left edge is the half of the unit circle with negative first coordinate. -/
def IsPuncturedBigon (n : ℕ) (X eL eR : Set (EuclideanSpace ℝ (Fin 2))) : Prop :=
  (∃ P : Finset (EuclideanSpace ℝ (Fin 2)), P.card = n ∧ (∀ p ∈ P, ‖p‖ < 1) ∧
    X = {p | ‖p‖ ≤ 1 ∧ p ≠ !₂[0, -1] ∧ p ≠ !₂[0, 1] ∧ p ∉ P}) ∧
  eL = {p | ‖p‖ = 1 ∧ p 0 < 0} ∧ eR = {p | ‖p‖ = 1 ∧ 0 < p 0}

end Skein
