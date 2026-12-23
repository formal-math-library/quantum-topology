/-
The dichromatic sum of a multigraph with two weights on each edge.
-/
import Canon.Graph.Rank
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Combinatorics.Graph.Delete

/-!
# The dichromatic sum of a weighted multigraph

Give each edge of a graph two weights, one for being present and one for being absent.  The sum over
all sets of edges of the products of the weights, with one variable that counts the components and
one that counts the independent cycles, generalises the Tutte polynomial and the partition function
of the Potts model.

## Main definitions

* `Published3.weightedDichromatic G x y c d`: the dichromatic sum of the graph `G` with the weights
  `x` and `y`. -/

namespace Published3

open Graph

open Classical in
/-- The **weighted dichromatic sum**, or coloured Tutte polynomial, of a finite multigraph `G` in
which each edge `e` has a weight `x e` for being present and a weight `y e` for being absent: the
sum over the sets `A` of edges of `(∏ e ∈ A, x e) (∏ e ∉ A, y e) c ^ (k(A) - 1) d ^ n(A)`, where
`k(A)` is the number of components of the graph with all the vertices of `G` and the edges in `A`,
and `n(A)` is the nullity of `A`.

See more: standard notion (Chmutov, Topological Tutte polynomial, arXiv:1708.08132 (after Bollobás and Riordan,
1999))
See more: standard notion (A. D. Sokal, The multivariate Tutte polynomial, 2005)
Convention: one component is not counted, so that a connected graph without edges has the value `1`; the source of the multivariate polynomial counts it and has the weights `y e = 1` and `d = 1`; the graph without vertices, which is outside the domain, has the value `1`. -/
noncomputable def weightedDichromatic {α β R : Type*} [Finite β] [CommSemiring R] (G : Graph α β)
    (x y : β → R) (c d : R) : R :=
  ∑ A ∈ (Set.toFinite E(G)).toFinset.powerset,
    (∏ e ∈ A, x e) * (∏ e ∈ (Set.toFinite E(G)).toFinset \ A, y e) *
      c ^ ((G.restrict A).numComponentsB - 1) * d ^ G.nullity A

end Published3
