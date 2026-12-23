import Canon.Published3.Braid.LoopAction
import Mathlib.GroupTheory.SemidirectProduct

/-!
# The semidirect product of a free group and a braid group

The braid group `B_n` acts on the free group `F_n` of the loops of an extra strand around the others
(`Canon.Published3.Braid.LoopAction`). The semidirect product for this action is the annular braid
group; it is identified with a group of braids on `n + 1` strands in
`Canon.Published3.Braid.LoopExtension`.

## Main definition

* `Published3.Braid.LoopExtension n`: the semidirect product `F_n ⋊ B_n`.
-/

namespace Published3.Braid

open _root_.Braid

/-- The semidirect product `F_n ⋊ B_n` of the free group on `n` generators and the braid group on
`n` strands, for the action `loopAction n`.

See more: birman-brendle-braids-survey p.57
See more: birman-brendle-braids-survey p.58 -/
abbrev LoopExtension (n : ℕ) : Type :=
  FreeGroup (Fin n) ⋊[loopAction n] BraidGroup n

end Published3.Braid
