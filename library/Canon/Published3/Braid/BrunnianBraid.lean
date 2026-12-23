/-
The standard Brunnian braids.
-/
import Canon.Braid.Pure
import Canon.Braid.Stabilisation
import Mathlib.GroupTheory.Commutator.Basic

/-!
# Brunnian braids

A braid is Brunnian if it becomes trivial as soon as any one of its strands is taken out.  On every
number of strands there is a standard one, an iterated commutator of full twists of neighbouring
strands.

## Main definitions

* `Published3.brunnianBraid n`: the standard Brunnian braid on `n + 2` strands.
-/

namespace Published3

open scoped commutatorElement

/-- The standard Brunnian braid on `n + 2` strands, which becomes trivial when any one of its
strands is taken out. With the full twist `A i j` of the strands `i` and `j` about each other it is
the iterated commutator of the full twists of neighbouring strands: `A 0 1` on two strands,
`⁅A 0 1, A 1 2⁆`, the braid of the Borromean rings, on three strands, `⁅⁅A 0 1, A 1 2⁆, A 2 3⁆` on
four strands, and so on.

See more: standard textbooks
Convention: the strands are numbered from `0`, and `⁅a, b⁆ = a b a⁻¹ b⁻¹`. -/
def brunnianBraid : (n : ℕ) → Braid.BraidGroup (n + 2)
  | 0 => Braid.PureBraidGroup.A 0 1
  | n + 1 => ⁅Braid.BraidGroup.inclSucc (n + 2) (brunnianBraid n),
      Braid.PureBraidGroup.A (Fin.last (n + 1)).castSucc (Fin.last (n + 2))⁆

end Published3
