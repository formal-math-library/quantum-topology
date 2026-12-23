import Mathlib.Logic.Equiv.Defs
import Mathlib.Order.Fin.Basic

/-!
# Gluing patterns

A gluing pattern of rank `n` records how `n` handles are attached to a disc along `2 n` intervals
of its boundary: the `i`-th handle has two ends, named `i` and `i'`, and the pattern sends the
`2 n` ends bijectively to the `2 n` intervals, the end `i` coming before the end `i'`.  The
surface with one marked boundary interval that a pattern describes is not constructed here.

## Main definitions

* `Surface.GluingPattern n`: the gluing patterns of rank `n`.
-/

namespace Surface

/-- A gluing pattern of rank `n`: a bijection `P` from the set of `2 n` symbols
`1, 1', …, n, n'` onto `{1, …, 2 n}` with `P(i) < P(i')` for every `i`.

The rank `0` is allowed; its only pattern is the empty map.  The surface that the pattern
describes (a disc with `n` handles, the `i`-th glued along the boundary intervals `P(i)` and
`P(i')` of the disc) is not part of this structure.

See more: bzbj-integrating-quantum-groups p.34
See more: bzbj-integrating-quantum-groups p.35
Convention: the symbol `i` is `Sum.inl` of the index `i - 1` in `Fin n` and the symbol `i'` is `Sum.inr` of it; the label `k` in `{1, …, 2 n}` is the element `k - 1` of `Fin (2 * n)`. -/
@[ext]
structure GluingPattern (n : ℕ) where
  /-- The bijection `P` from the symbols to the labels. -/
  toEquiv : Fin n ⊕ Fin n ≃ Fin (2 * n)
  /-- The label of `i` is smaller than the label of `i'`. -/
  lt' : ∀ i : Fin n, toEquiv (Sum.inl i) < toEquiv (Sum.inr i)

end Surface
