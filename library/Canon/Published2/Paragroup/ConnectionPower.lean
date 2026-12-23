import Canon.Published2.Paragroup.ProductConnection

/-!
# Powers of connections

## Main definitions

* `Published2.Paragroup.BiunitaryConnection.power`: the product of `n` copies of a connection from a
  graph to itself.
-/

namespace Published2.Paragroup.BiunitaryConnection

variable {V : Type} [Fintype V] [DecidableEq V] {K : WeightedGraph V}

/-- The `n`-th *power* of a connection `β` from a graph to itself: the product of `n` copies of `β`.
For `n = 0` it is the identity connection of the graph.

The product of `n` copies of a connection `α` and `n` copies of its conjugate, in turn, is the
`n`-th power of the product of `α` and its conjugate.

See more: asaeda-haagerup-exotic-subfactors p.41 -/
def power (β : BiunitaryConnection K K) : ℕ → BiunitaryConnection K K
  | 0 => one K
  | n + 1 => (β.power n).product β

end Published2.Paragroup.BiunitaryConnection
