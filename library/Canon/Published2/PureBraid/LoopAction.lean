/-
The action of pure braids on the loops of one more strand.
-/
import Canon.Lemmas.Braid.Combing.Basic

/-!
# The action of pure braids on a free group

The pure braids on `n + 1` strands in which only the last strand moves form a free group on the `n`
loops round the other strands. Pure braids on `n` strands act on it by conjugation.

## Main definitions

* `Published2.PureBraid.loopAction`: the action of pure braids on the free group.
-/

namespace Published2.PureBraid

open Braid

/-- Artin's action of the pure braid group on `n` strands on the free group on `n` letters `x_k`,
the loops of one more strand round the `n` strands: a braid acts on a loop by conjugation, that is,
the loop is pushed through the braid. It is the restriction to pure braids of the action of the
braid group in which `σ i` sends `x_i` to `x_{i+1}` and `x_{i+1}` to `x_{i+1}⁻¹ x_i x_{i+1}`, and
fixes the other letters.

See more: cdm-vassiliev-book p.362
See more: rolfsen-tutorial-braid-groups p.7
Convention: strands and letters are numbered from 0. The formula is that of conjugation by `σ i`; the automorphism of the second source for `σ i` is its inverse. -/
def loopAction (n : ℕ) : ↥(PureBraidGroup n) →* MulAut (FreeGroup (Fin n)) :=
  pureArtin n

end Published2.PureBraid
