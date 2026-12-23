/-
The signed sequence of the adjoint of a 1-morphism.
-/
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Algebra.Ring.Units

/-!
# Adjoints of signed sequences

In the Khovanov–Lauda 2-category a signed sequence `s` gives a composite `E_s` of the generating
1-morphisms `E_i` and `F_i`.  These generators are adjoint to each other on both sides, so the
adjoint of `E_s` is again given by a signed sequence.

## Main definitions

* `Published3.adjointSequence s`: the signed sequence of the adjoint of `E_s`.
-/

universe u

namespace Published3

/-- The **signed sequence of the adjoint** of the 1-morphism `E_s`, for a signed sequence
`s = s₁ s₂ ⋯ sₘ` of terms `+i` and `-i`: it is `-sₘ ⋯ -s₂ -s₁`, the terms in the opposite order and
with the opposite signs.

See more: khovanov-lauda-iii p.38
Convention: the term `+i` is the pair `(1, i)` and `-i` the pair `(-1, i)`; the grading shift of the adjoint is not part of the sequence. -/
def adjointSequence {I : Type u} (s : List (ℤˣ × I)) : List (ℤˣ × I) :=
  (s.map fun t => (-t.1, t.2)).reverse

end Published3
