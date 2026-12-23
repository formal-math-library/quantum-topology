import Canon.Skein.Cluster.FockGoncharov.Quantum
import Mathlib.Algebra.MonoidAlgebra.Module

namespace FockGoncharovQuantumSide

theorem isHighestTerm_monomial_basis_iff {R I : Type*} [Semiring R]
    (F : AddMonoidAlgebra R (I → ℤ)) (a : I → ℤ) :
    (AddMonoidAlgebra.basis (I → ℤ) R).IsHighestTerm F a ↔
      a ∈ F.coeff.support ∧ ∀ c ∈ F.coeff.support, c ≤ a :=
  Iff.rfl

end FockGoncharovQuantumSide
