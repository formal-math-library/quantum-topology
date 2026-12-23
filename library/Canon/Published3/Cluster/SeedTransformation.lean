/-
Cluster transformations of seeds with frozen vertices, after Fock and Goncharov and after Goncharov
and Shen.
-/
import Canon.Cluster.ExchangeMatrix

/-!
# Cluster transformations of seeds

A cluster transformation of seeds is a composite of mutations and isomorphisms.  Since an
isomorphism can be moved past a mutation, it is a sequence of mutations followed by one isomorphism.

## Main definition

* `Published3.IsSeedTransformation`: the mutations `ks` and the bijection `σ` form a cluster
  transformation from one seed to another.
-/

namespace Published3

open Cluster

/-- The mutations `ks`, the first one first, followed by the bijection `σ` of the vertices form a
**cluster transformation** from the seed with the exchange matrix `ε` and the exchangeable vertices
`ex` to the seed with `ε'` and `ex'`:

* every mutation is at an exchangeable vertex;
* `σ` carries the exchangeable vertices onto the exchangeable ones, and so the frozen vertices onto
  the frozen ones;
* `σ` carries the mutated matrix to `ε'` at all pairs of vertices that are not both frozen.

See more: fock-goncharov-cluster-ensembles p.8
See more: goncharov-shen-donaldson-thomas-trasnsformations p.51
See more: goncharov-shen-donaldson-thomas-trasnsformations p.87
Convention: the mutations come first and the isomorphism last, a form to which every composite of both reduces; the entries between two frozen vertices, which mutations at the others change and no mutation formula uses, are left out of the comparison. Generalisation: any integer matrix, skew-symmetric or not. -/
def IsSeedTransformation {I J : Type*} [DecidableEq I] (ex : Set I) (ε : Matrix I I ℤ)
    (ex' : Set J) (ε' : Matrix J J ℤ) (ks : List I) (σ : I ≃ J) : Prop :=
  (∀ k ∈ ks, k ∈ ex) ∧ (∀ i, σ i ∈ ex' ↔ i ∈ ex) ∧
    ∀ i j, i ∈ ex ∨ j ∈ ex → ε' (σ i) (σ j) = ks.foldl (matrixMutation id) ε i j

end Published3
