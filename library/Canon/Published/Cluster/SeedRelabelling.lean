/-
Relabelling of seeds with coefficients in a semifield.
-/
import Canon.Cluster.SemifieldSeed

/-!
# Relabelled seeds

A labelled seed `(x, y, B)` and a permutation of its labels give another labelled seed, with the
same cluster variables, coefficients and exchange matrix up to their numbering.

## Main definitions

* `Published.Cluster.relabel S σ`: the seed `S` with its labels permuted by `σ`.
-/

namespace Published.Cluster

open ClusterAlgebra _root_.Cluster

variable {P : Type*} [CoefficientSemifield P] {F : Type*} [Field F]
  [Algebra (MonoidAlgebra ℤ P) F] {ι : Type*}

/-- The seed `S` with its labels permuted by `σ`: the cluster variable, the coefficient and the
row and column of the exchange matrix that have the label `i` in the new seed are those that have
the label `σ i` in `S`.

See more: fomin-zelevinsky-cluster-algebras-i p.26
See more: fomin-zelevinsky-cluster-algebras-i p.27
See more: msw-bases-cluster-algebras p.7 -/
def relabel (S : SemifieldSeed P F ι) (σ : Equiv.Perm ι) : SemifieldSeed P F ι where
  x i := S.x (σ i)
  y i := S.y (σ i)
  B := S.B.submatrix σ σ
  algebraicIndependent := S.algebraicIndependent.comp σ σ.injective
  generates := by
    rw [← S.generates, ← σ.surjective.range_comp S.x]
    rfl
  skewSymmetrizable := by
    obtain ⟨d, hd, h⟩ := S.skewSymmetrizable
    exact ⟨fun i => d (σ i), fun i => hd (σ i), fun i j => h (σ i) (σ j)⟩

end Published.Cluster
