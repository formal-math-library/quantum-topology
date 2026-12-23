/-
The standard braid word of a torus link.
-/
import Mathlib.Data.List.FinRange

/-!
# The standard word of a torus braid

The torus link `T(p, q)` is the closure of a braid on `p` strands that goes `q` times through the
generators `σ₁, …, σ_{p-1}`.  This file gives the word.  A letter `(i, true)` stands for the
generator `σ_{i+1}` and `(i, false)` for its inverse, as in the library's closed braids; the
element of the braid group that the word represents is `Braid.torusBraid p q`.

## Main definitions

* `Published3.torusBraidWord p q`: the positive word `(σ₁ σ₂ ⋯ σ_{p-1}) ^ q`.
-/

namespace Published3

/-- The positive braid word `(σ₁ σ₂ ⋯ σ_{p-1}) ^ q` on `p` strands: the list of the `p - 1`
generators in increasing order, written `q` times.  Its closure is the torus link `T(p, q)`.

See more: hogancamp-mellit-torus-link-homology p.5
Convention: the letter `(i, true)` is the generator of index `i + 1`; for `q = 0` and for `p ≤ 1` the word is empty. -/
def torusBraidWord (p q : ℕ) : List (Fin (p - 1) × Bool) :=
  (List.replicate q ((List.finRange (p - 1)).map fun i => (i, true))).flatten

end Published3
