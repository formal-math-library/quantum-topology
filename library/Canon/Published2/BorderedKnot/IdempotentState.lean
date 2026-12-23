import Canon.BorderedKnot.SliceAlgebra
import Mathlib.Data.Finset.Sort

/-!
# Relations between idempotent states

An idempotent state of a slice chooses some of the intervals between the points where a horizontal
line meets a knot diagram.

## Main definitions

* `Published2.BorderedKnot.complement x`: the state of the other intervals.
* `Published2.BorderedKnot.IsCloseEnough x y`: no interval moves by more than one step from `x` to
  `y`.
-/

namespace Published2.BorderedKnot

open _root_.BorderedKnot

variable {m k : ℕ}

/-- The idempotent state complementary to `x`: it consists of those of the intervals `0, …, m` that
`x` leaves out.

See more: ozsvath-szabo-kauffman-states-bordered p.36 -/
def complement (x : IdemState m k) : IdemState m (m + 1 - k) :=
  ⟨Finset.range (m + 1) \ x.1, Finset.mem_powersetCard.2 ⟨Finset.sdiff_subset, by
    rw [Finset.card_sdiff_of_subset (Finset.mem_powersetCard.1 x.2).1, Finset.card_range, x.card]⟩⟩

/-- Two idempotent states are close enough if, for every `i`, the `i`-th intervals of `x` and `y`
from the left coincide or are neighbours.

See more: ozsvath-szabo-kauffman-states-bordered p.31 -/
def IsCloseEnough (x y : IdemState m k) : Prop :=
  ∀ i : Fin k, |(x.1.orderEmbOfFin x.card i : ℤ) - y.1.orderEmbOfFin y.card i| ≤ 1

end Published2.BorderedKnot
