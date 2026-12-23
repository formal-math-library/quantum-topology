import Canon.Published2.Paragroup.FourGraphs
import Canon.Published2.Paragroup.StringAlgebra

/-!
# Biunitary connections between two graphs

A biunitary connection from a graph `K` to a graph `L` consists of vertical edges between their
vertices and of a value for every cell with upper edge in `K` and lower edge in `L`.

## Main definitions

* `Published2.Paragroup.BiunitaryConnection`: biunitary connections from a graph to another.
-/

namespace Published2.Paragroup

variable {V W : Type}

/-- The four graphs made of two weighted graphs and of vertical edges between them. -/
abbrev fourGraphs (K : WeightedGraph V) (L : WeightedGraph W) (Edge : V → W → Type)
    [∀ v w, Fintype (Edge v w)] [∀ v w, DecidableEq (Edge v w)]
    (side_eq : ∀ v w, Edge v w → K.graph.side v = L.graph.side w) : FourGraphs V W where
  upper := K.graph
  lower := L.graph
  Edge := Edge
  side_eq := side_eq
  upperWeight := K.weight
  lowerWeight := L.weight
  upperWeight_pos := K.weight_pos
  lowerWeight_pos := L.weight_pos

/-- A biunitary connection from a finite weighted graph `K` to another one, `L`: finitely many
vertical edges between their vertices, and a biunitary connection on the four graphs with the upper
graph `K` and the lower graph `L`. The weights of `K` and `L` satisfy the Perron–Frobenius condition
for the vertical edges as well.

See more: amp-classification-subfactors-index p.11
See more: asaeda-haagerup-exotic-subfactors p.14
Convention: the graphs may be disconnected. -/
structure BiunitaryConnection [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (K : WeightedGraph V) (L : WeightedGraph W) where
  /-- The vertical edges from a vertex of `K` to a vertex of `L`. -/
  Edge : V → W → Type
  /-- There are finitely many vertical edges between two vertices. -/
  [fintypeEdge : ∀ v w, Fintype (Edge v w)]
  /-- Vertical edges can be compared. -/
  [decidableEqEdge : ∀ v w, DecidableEq (Edge v w)]
  /-- Vertical edges join vertices on the same side. -/
  side_eq : ∀ v w, Edge v w → K.graph.side v = L.graph.side w
  /-- The values of the cells. -/
  value : (fourGraphs K L Edge side_eq).Connection
  /-- The two conditions of Ocneanu. -/
  isBiunitary : value.IsBiunitary
  /-- The Perron–Frobenius eigenvalue of the vertical edges. -/
  dim : ℝ
  /-- The eigenvalue is positive, so every vertex has a vertical edge. -/
  dim_pos : 0 < dim
  /-- The Perron–Frobenius condition for vertical edges at a vertex of `K`. -/
  sum_lower : ∀ v, ∑ w, Fintype.card (Edge v w) * L.weight w = dim * K.weight v
  /-- The Perron–Frobenius condition for vertical edges at a vertex of `L`. -/
  sum_upper : ∀ w, ∑ v, Fintype.card (Edge v w) * K.weight v = dim * L.weight w

namespace BiunitaryConnection

variable [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
  {K : WeightedGraph V} {L : WeightedGraph W} (α : BiunitaryConnection K L)

instance (v : V) (w : W) : Fintype (α.Edge v w) := α.fintypeEdge v w

instance (v : V) (w : W) : DecidableEq (α.Edge v w) := α.decidableEqEdge v w

end BiunitaryConnection

end Published2.Paragroup
