/-
The braid word of the cycle braid.
-/
import Mathlib.Data.List.FinRange

/-!
# The word `σ_k ⋯ σ_2 σ_1`

The product of all Artin generators in decreasing order is the braid in which one strand passes all
the others.  It takes the place of the half twist in the theory of the band generators.  Its
permutation is one cycle, so that it closes to a knot, which is trivial.

## Main definition

* `Published3.Braid.cycleWord k b`: the word `σ_k ⋯ σ_2 σ_1` on `k + 1` strands, or the word of the
  inverse letters.
-/

namespace Published3.Braid

/-- The word `σ_k ⋯ σ_2 σ_1` in the Artin generators of the braid group on `k + 1` strands, which
represents the *cycle braid* `δ`.  With `b = false` all letters are replaced by their inverses,
which gives the mirror image `σ_k⁻¹ ⋯ σ_2⁻¹ σ_1⁻¹`.

See more: birman-brendle-braids-survey p.62
See more: birman-brendle-braids-survey p.69
Convention: the letters are numbered from `0`, so that the word is `(k - 1, b), …, (1, b), (0, b)`; the flag `true` marks a generator and `false` an inverse. -/
def cycleWord (k : ℕ) (b : Bool) : List (Fin (k + 1 - 1) × Bool) :=
  (List.finRange k).reverse.map fun i => (i, b)

end Published3.Braid
