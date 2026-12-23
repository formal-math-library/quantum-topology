/-
Isomorphisms of the ambient fields that transport one seed into another.
-/
import Canon.Cluster.SemifieldSeed

/-!
# Transport of seeds

Let `F` and `F'` be ambient fields over the same coefficient semifield `P`. An isomorphism
`F → F'` of `ℤP`-algebras transports a seed of `F` into a seed of `F'` if it carries the cluster
variables of the first to those of the second, and the coefficients and the exchange matrices of the
two seeds agree under this correspondence. Cluster algebras whose seeds are related in this way are
strongly isomorphic.

* `Published.Cluster.Transports φ σ S S'`: the isomorphism `φ` transports the seed `S` into the
  seed `S'`, the label `i` of `S` becoming the label `σ i` of `S'`.
-/

namespace Published.Cluster

open ClusterAlgebra _root_.Cluster

variable {P : Type*} [CoefficientSemifield P] {F F' : Type*} [Field F] [Field F']
  [Algebra (MonoidAlgebra ℤ P) F] [Algebra (MonoidAlgebra ℤ P) F'] {ι ι' : Type*}

/-- The `ℤP`-algebra isomorphism `φ : F → F'` *transports* the seed `S = (x, y, B)` of `F` into the
seed `S' = (x', y', B')` of `F'` along the bijection `σ` of their labels: `φ` sends the cluster
variable `x_i` to `x'_{σ i}`, and `y'_{σ i} = y_i` and `b'_{σ i, σ j} = b_ij` for all labels `i`
and `j`.

See more: fomin-zelevinsky-cluster-algebras-ii p.5
Convention: the source indexes coefficients and matrices by the cluster variables themselves; the seeds here are labelled, so the bijection of the labels is an argument, which `φ` determines. -/
structure Transports (φ : F ≃ₐ[MonoidAlgebra ℤ P] F') (σ : ι ≃ ι') (S : SemifieldSeed P F ι)
    (S' : SemifieldSeed P F' ι') : Prop where
  /-- Cluster variables go to cluster variables. -/
  map_x : ∀ i, φ (S.x i) = S'.x (σ i)
  /-- The coefficients agree. -/
  y_eq : ∀ i, S'.y (σ i) = S.y i
  /-- The exchange matrices agree. -/
  B_eq : ∀ i j, S'.B (σ i) (σ j) = S.B i j

end Published.Cluster
