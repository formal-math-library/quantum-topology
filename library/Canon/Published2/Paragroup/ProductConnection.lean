import Canon.Lemmas.Links2.Paragroup.HalfTurn
import Canon.Lemmas.Links2.Paragroup.ProductConnection

/-!
# Conjugates and products of connections

The conjugate of a connection from `K` to `L` turns its cells by half a turn.  The product of a
connection from `K` to `L` and a connection from `L` to `M` puts the cells of the first above those
of the second.

## Main definitions

* `Published2.Paragroup.BiunitaryConnection.one`: the identity connection of a graph.
* `Published2.Paragroup.BiunitaryConnection.conjugate`: the connection turned by half a turn.
* `Published2.Paragroup.BiunitaryConnection.product`: the product of two connections.
-/

namespace Published2.Paragroup.BiunitaryConnection

/-- The identity connection of a finite weighted graph: every vertex has one vertical edge, to
itself, and the value of a cell is one or zero according as its upper and its lower edge agree.

See more: standard textbooks -/
def one {V : Type} [Fintype V] [DecidableEq V] (K : WeightedGraph V) : BiunitaryConnection K K where
  Edge v w := PLift (v = w)
  side_eq _ _ e := congrArg K.graph.side e.down
  value := fun _ _ _ _ k m n l =>
    if k.cast (congrArg₂ K.graph.adj m.down n.down) = l then 1 else 0
  isBiunitary := isBiunitary_one K
  dim := 1
  dim_pos := one_pos
  sum_lower v := by simp [card_plift_eq]
  sum_upper v := by simp [card_plift_eq]

variable {U V W : Type} [Fintype U] [Fintype V] [Fintype W] [DecidableEq U] [DecidableEq V]
  [DecidableEq W] {K : WeightedGraph U} {L : WeightedGraph V} {M : WeightedGraph W}

/-- The conjugate of a connection from `K` to `L`, a connection from `L` to `K`: every cell is
turned by half a turn. By renormalisation, its value at a cell turned upside down is the conjugate
of the value of the cell, times the square root of a quotient of weights.

See more: asaeda-haagerup-exotic-subfactors p.19 -/
def conjugate (α : BiunitaryConnection K L) : BiunitaryConnection L K where
  Edge w v := α.Edge v w
  side_eq w v e := (α.side_eq v w e).symm
  value := fun c d a b l m n k =>
    α.value (k.cast (K.graph.adj_comm a b)) n m (l.cast (L.graph.adj_comm c d))
  isBiunitary := α.isBiunitary.halfTurn
  dim := α.dim
  dim_pos := α.dim_pos
  sum_lower := α.sum_upper
  sum_upper := α.sum_lower

/-- The product of a connection from `K` to `L` and a connection from `L` to `M`. Its vertical edges
are the pairs of a vertical edge of the first and one of the second that starts where the first one
ends. The value of a cell is the sum, over all edges of `L` that divide it into a cell of the first
connection above a cell of the second one, of the products of the values of these two cells.

See more: asaeda-haagerup-exotic-subfactors p.17 -/
def product (α : BiunitaryConnection K L) (β : BiunitaryConnection L M) :
    BiunitaryConnection K M where
  Edge u w := Σ v, α.Edge u v × β.Edge v w
  side_eq _ _ e := (α.side_eq _ _ e.2.1).trans (β.side_eq _ _ e.2.2)
  value := fun _ _ _ _ k m n l => ∑ i : Fin (L.graph.adj m.1 n.1),
    α.value k m.2.1 n.2.1 i * β.value i m.2.2 n.2.2 l
  isBiunitary := isBiunitary_product α β
  dim := α.dim * β.dim
  dim_pos := mul_pos α.dim_pos β.dim_pos
  sum_lower := sum_productEdge_lower α β
  sum_upper := sum_productEdge_upper α β

end Published2.Paragroup.BiunitaryConnection
