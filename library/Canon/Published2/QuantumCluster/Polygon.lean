/-
The pairs of indices of a feed of finite type, and the length of their polygon relation.
-/
import Canon.Cluster.RationalFeed
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.Fin.VecNotation

/-!
# Polygon relations of a feed

Two indices `i`, `j` of a feed with `ε i j = -p ε j i = ± p`, where `p` is `0`, `1`, `2` or `3`,
span a feed of rank two whose Dynkin diagram is `A₁ × A₁`, `A₂`, `B₂` or `G₂`.  With the Coxeter
number `h` of the diagram, `h + 2` rounds of a mutation in the direction `i` followed by the
exchange of `i` and `j` are a trivial cluster transformation.

## Main definitions

* `Published2.QuantumCluster.IsPolygonPair`: these pairs of indices.
* `Published2.QuantumCluster.polygonLength`: the number `h + 2`.
-/

open Cluster

namespace Published2.QuantumCluster

/-- The different indices `i` and `j` of the feed `f` have a polygon relation, of the Dynkin type of
rank two numbered by `p`: `ε i j = -p ε j i = ± p`, with `p = 0, 1, 2, 3` for `A₁ × A₁`, `A₂`, `B₂`,
`G₂`.

See more: fock-goncharov-cluster-ensembles p.9
See more: fock-goncharov-quantum-dilogarithm p.37
Convention: both signs are taken, as the first source prints -p and the second p. -/
def IsPolygonPair {I : Type*} [Finite I] (f : RationalFeed I) (p : Fin 4) (i j : I) : Prop :=
  i ≠ j ∧ f.ε i j = -((p : ℕ) * f.ε j i) ∧ |f.ε i j| = (p : ℕ)

/-- The number `h + 2` of rounds of the polygon relation of the Dynkin type of rank two numbered by
`p = 0, 1, 2, 3`, for its Coxeter number `h = 2, 3, 4, 6`.

See more: fock-goncharov-cluster-ensembles p.9
See more: fock-goncharov-quantum-dilogarithm p.13 -/
def polygonLength (p : Fin 4) : ℕ :=
  ![2, 3, 4, 6] p + 2

end Published2.QuantumCluster
