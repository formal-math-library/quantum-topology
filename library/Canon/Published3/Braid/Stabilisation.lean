import Canon.Published3.Braid.Shift

/-!
# The stabilisation of a braid

A braid on `n` strands is stabilised by adding a straight strand on the right and then one crossing
of the two last strands. The closure of the braid does not change.

## Main definitions

* `Published3.Braid.stabilisation hn ε β`: the braid `β σ_n^ε` on `n + 1` strands.
-/

namespace Published3.Braid

open _root_.Braid

/-- The **stabilisation** of the braid `β` on `n ≥ 1` strands with the sign `ε = ±1`: the braid
`β σ_n^ε` on `n + 1` strands, in which `β` is followed by one crossing, or inverse crossing, of its
last strand with a new strand on the right.

See more: orevkov-shevchishin-markov-theorem-transversal p.1
See more: clay-rolfsen-ordered-groups p.98
See more: murakami-intro-volume-conjecture p.4
Convention: generators are numbered from 0, so that the sources' `σ_n` is the generator `σ (n - 1)` of `B_{n+1}`. -/
def stabilisation {n : ℕ} (hn : 0 < n) (ε : ℤˣ) (β : BraidGroup n) : BraidGroup (n + 1) :=
  inclusion n.le_succ β * BraidGroup.σ (n := n + 1) ⟨n - 1, Nat.sub_lt hn one_pos⟩ ^ (ε : ℤ)

end Published3.Braid
