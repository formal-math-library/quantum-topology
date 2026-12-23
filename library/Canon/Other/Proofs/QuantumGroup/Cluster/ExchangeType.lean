import Canon.Other.Proofs.QuantumGroup.Cluster.UpperAlgebra

/-!
# The exchange type of a quantum cluster algebra

The exchange type of a quantum seed is the class, under mutation and relabelling, of the principal
part of its exchange matrix: the matrices that occur as principal parts of the seeds mutation
equivalent to it.
-/

namespace Canon.QuantumSeed

variable {ι : Type*} [DecidableEq ι] [Fintype ι] {ex : Finset ι}
  {k : Type*} [CommRing k] {v : kˣ} {F : Type*} [DivisionRing F] [Algebra k F]

/-- The matrix `A` belongs to the exchange type of the seed `S`, and of its quantum cluster
algebra: after a relabelling of the mutable indices it is the principal part (the square submatrix
at the mutable indices) of the exchange matrix of a seed mutation equivalent to `S`.

-/
def HasExchangeType {m : Type*} (S : QuantumSeed v F ex) (A : Matrix m m ℤ) : Prop :=
  ∃ (S' : QuantumSeed v F ex) (e : m ≃ ex),
    MutationEquivalent S S' ∧ ∀ a b, S'.B (e a) (e b) = A a b

end Canon.QuantumSeed
