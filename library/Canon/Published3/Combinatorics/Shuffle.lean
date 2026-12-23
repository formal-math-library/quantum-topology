/-
The set of shuffles of two blocks.
-/
import Mathlib.Data.Fintype.Perm
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Shuffles

A `(p, q)`-shuffle is a permutation of `p + q` places that keeps the order of the first `p` places
and the order of the last `q` places, as the riffle of two packs of `p` and of `q` cards does.

## Main definitions

* `Published3.shuffles p q`: the finite set of the `(p, q)`-shuffles.
-/

namespace Published3

/-- The set `Sh(p, q)` of the **`(p, q)`-shuffles**: the permutations `σ` of the places
`0, …, p + q - 1` with `σ 0 < σ 1 < ⋯ < σ (p - 1)` and `σ p < σ (p + 1) < ⋯ < σ (p + q - 1)`. So the
place `i` goes to the place `σ i`, and the two blocks, the first `p` places and the last `q` places,
keep their order.

See more: loday-vallette-algebraic-operads p.30
See more: altschuler-freidel-vassiliev-knot-invariants p.13
Convention: the places are numbered from `0`, where the sources number them from `1`. -/
def shuffles (p q : ℕ) : Finset (Equiv.Perm (Fin (p + q))) :=
  Finset.univ.filter fun σ =>
    (∀ i j : Fin p, i < j → σ (Fin.castAdd q i) < σ (Fin.castAdd q j)) ∧
      ∀ i j : Fin q, i < j → σ (Fin.natAdd p i) < σ (Fin.natAdd p j)

end Published3
