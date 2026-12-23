import Canon.Published3.Braid.Word
import Mathlib.Data.List.FinRange

/-!
# The word of the half twist

## Main definitions

* `Published3.halfTwistWord n`: the standard positive word for Garside's half twist `Δ_n`.
-/

namespace Published3

/-- The standard word for the half twist `Δ_n` of `n` strands: the blocks
`σ (n - 2), σ (n - 3), …, σ k` for `k = 0, 1, …, n - 2`, in this order, all letters being positive.

See more: birman-brendle-braids-survey p.62
Convention: the generators are numbered from `0`, so `σ i` is the source's `σ_{i+1}`. -/
def halfTwistWord (n : ℕ) : Braid.Word n :=
  (List.finRange (n - 1)).flatMap fun k =>
    ((List.finRange (n - 1)).filter (k ≤ ·)).reverse.map fun i => (i, true)

end Published3
