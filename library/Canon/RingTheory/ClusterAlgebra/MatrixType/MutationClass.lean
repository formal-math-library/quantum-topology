import Canon.RingTheory.ClusterAlgebra.MatrixType
import Canon.RingTheory.ClusterAlgebra.Basic

namespace Matrix

variable {I : Type*} [DecidableEq I]

/-- `B` has cluster type `T`: `B` is mutation-equivalent, up to a simultaneous permutation of rows
and columns, to a matrix `B'` with `B'.IsOfCartanType T`. A mutation step is the library's
`Matrix.mutate` at `k`, applied to `B` with no rows, restricted to its principal part.
See FST p. 21, after Thm 6.5.
`IsOfCartanType` is the base step (`B = B(Γ)`, `Γ` an orientation of `T`); the type of a cluster
algebra is `ClusterAlgebra.ExchangePattern.IsOfClusterType`. Not claimed: that `T` is unique.
See more: Fomin–Shapiro–Thurston, Cluster algebras and triangulated surfaces I, p. 21, after Thm 6.5.
See more: Berenstein–Zelevinsky, Quantum cluster algebras, §2, formula (2.1).
Catalogue: qt-def-cluster-type-cartan-killing-type-of-a-cluster-algebra. -/
def HasClusterType (B : Matrix I I ℤ) (T : List CartanMatrix.ClusterDynkinType) : Prop :=
  ∃ (B' : Matrix I I ℤ) (σ : Equiv.Perm I),
    Relation.ReflTransGen (fun A A' : Matrix I I ℤ =>
      ∃ k, A' = ((fromRows A (0 : Matrix Empty I ℤ)).mutate k).submatrix Sum.inl id) B
      (reindex σ σ B') ∧ B'.IsOfCartanType T

end Matrix
