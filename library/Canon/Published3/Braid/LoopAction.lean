import Canon.Lemmas.Braid.Combing.Artin

/-!
# The action of the braid group on the loops of an extra strand

The braid group `B_n` acts on the fundamental group of the disc with `n` punctures, a free group
on `n` generators. In the braid group on one strand more this is the action by conjugation on the
loops that the extra strand makes around the others.

## Main definitions

* `Published3.Braid.loopAction n`: the action of `B_n` on the free group `F_n`.

The semidirect product for this action is defined in `Canon.Published3.Braid.LoopSemidirect`.
-/

namespace Published3.Braid

open _root_.Braid

/-- The action of the braid group `B_n` on the free group `F_n`, seen as the fundamental group of
the disc with `n` punctures: the generator `σ i` sends `x_i` to `x_{i+1}` and `x_{i+1}` to
`x_{i+1}⁻¹ x_i x_{i+1}` and fixes the other free generators.

See more: birman-brendle-braids-survey p.58
Convention: generators are counted from 0; the action is from the left, a product of braids acts with its right factor first. -/
def loopAction (n : ℕ) : BraidGroup n →* MulAut (FreeGroup (Fin n)) :=
  BraidGroup.artin n

end Published3.Braid
