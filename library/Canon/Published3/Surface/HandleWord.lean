import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.GroupTheory.FreeGroup.Basic

/-!
# Loops around consecutive handles

The fundamental group of a surface of genus `g` with one boundary circle is free on
`a_0, b_0, …, a_{g-1}, b_{g-1}`. A loop around some consecutive handles is the product of their
commutators; the loop around all handles is the boundary.

## Main definitions

* `Published3.handleWord g p q`: the loop around the handles `p, …, q - 1`.
-/

namespace Published3

open commutatorElement

/-- The product `[a_p, b_p] ⋯ [a_{q-1}, b_{q-1}]` in the free group on
`a_0, b_0, …, a_{g-1}, b_{g-1}`: the loop around the handles `p, …, q - 1` of a surface of genus `g`
with one boundary circle. For `p = 0` it is the product of the first `q` commutators.

See more: standard notion (B. Farb and D. Margalit, A Primer on Mapping Class Groups)
Convention: `(i, 0)` stands for `a_i` and `(i, 1)` for `b_i`; numbers `i` outside `0, …, g - 1` are left out. -/
def handleWord (g p q : ℕ) : FreeGroup (Fin g × Fin 2) :=
  (((List.finRange g).filter fun i => p ≤ i.val ∧ i.val < q).map fun i =>
    ⁅FreeGroup.of (i, (0 : Fin 2)), FreeGroup.of (i, 1)⁆).prod

end Published3
