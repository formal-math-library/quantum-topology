import Mathlib.Algebra.Order.Ring.Nat

/-!
# Christoffel paths

Among the lattice paths from the origin to a point `(a, b)` that do not go below the segment between
them there is one that is closest to the segment.  It is a discrete picture of the segment, and the
word that writes its steps is a Christoffel word.

## Main definitions

* `Published3.christoffelPath`: the upper Christoffel path of a given slope.
-/

namespace Published3

/-- The **upper Christoffel path** of slope `b / a`: the lattice path with unit steps to the right
and upwards that starts at the origin, does not go below the line through the origin and `(a, b)`,
and is as close to this line as possible.  So it goes to the right whenever this does not lead below
the line.  Its place after `n` steps is `christoffelPath a b n`.

Original citation: Berstel, Lauve, Reutenauer, Saliola, Combinatorics on Words.
See more: standard notion (De Luca and Fici, Some results on digital segments and balanced words,
arXiv:2211.09417, Definition 2)
Convention: the path goes on for ever, and its first `a + b` steps are the path from the origin to `(a, b)`; the numbers `a` and `b` need not be coprime. -/
def christoffelPath (a b : ℕ) : ℕ → ℕ × ℕ
  | 0 => (0, 0)
  | n + 1 =>
    let p := christoffelPath a b n
    if b * (p.1 + 1) ≤ a * p.2 then (p.1 + 1, p.2) else (p.1, p.2 + 1)

end Published3
