/-
The combing of pure braids.
-/
import Canon.Braid.PureForget
import Canon.Published2.PureBraid.LoopAction

/-!
# Combing pure braids

The pure braids on `n + 1` strands in which only the last strand moves form a free group on the `n`
loops round the other strands, and the pure braid group on `n + 1` strands is the semidirect product
of this free group and the pure braid group on `n` strands.

## Main definitions

* `Published2.PureBraid.combingEquiv`: the isomorphism of `P_{n+1}` with `F_n ⋊ P_n`.
-/

namespace Published2.PureBraid

open Braid

/-- Artin's combing: the isomorphism of the pure braid group on `n + 1` strands with the semidirect
product of the free group on `n` letters and the pure braid group on `n` strands. The letter `x_k`
stands for the braid in which the last strand makes a full twist round the strand `k`, and a pure
braid on `n` strands for the same braid with a straight strand added.

See more: cdm-vassiliev-book p.362
See more: rolfsen-tutorial-braid-groups p.5
Convention: a braid is the product of its free factor, on the left, and its factor on `n` strands, as in the first source. -/
noncomputable def combingEquiv (n : ℕ) :
    ↥(PureBraidGroup (n + 1)) ≃* FreeGroup (Fin n) ⋊[loopAction n] ↥(PureBraidGroup n) :=
  combing n

end Published2.PureBraid
