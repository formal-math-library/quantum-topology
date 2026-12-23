import Canon.Cluster.SemifieldSeed

/-!
# Sequences of seed mutations

A seed can be mutated at each of its labels, and the result is again a seed with the same labels.
A sequence of labels therefore leads from a seed to another one.

## Main definitions

* `Published.Cluster.IsMutationPath S ks S'`: the sequence of mutations at the labels `ks` leads
  from the seed `S` to the seed `S'`.
-/

namespace Published.Cluster

open _root_.Cluster ClusterAlgebra

variable {P : Type*} [CoefficientSemifield P] {F : Type*} [Field F] [Algebra (MonoidAlgebra ℤ P) F]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The seed `S'` **is obtained from the seed `S` by the sequence of mutations** at the labels
`ks = [k₁, …, k_N]`, in this order: `S' = μ_{k_N} ⋯ μ_{k₁} S`. For the empty sequence, `S' = S`.

See more: fomin-zelevinsky-cluster-algebras-ii p.4 -/
def IsMutationPath (S : SemifieldSeed P F ι) (ks : List ι) (S' : SemifieldSeed P F ι) : Prop :=
  S' = ks.foldl SemifieldSeed.mutate S

end Published.Cluster
