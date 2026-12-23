/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.StandardForms.ClusterType.Proofs.Classification

/-!
# Series of finite type

Being of finite type depends on the exchange type of the exchange matrix alone, and every matrix
of the series of a seed of finite type has a matrix of the same exchange type with a Cartan
counterpart of finite type.

## Main results

* `StandardForms.ClusterType.isFiniteType_iff_exists_sameExchangeType`: finite type read from the
  exchange type of the exchange matrix.
-/

namespace StandardForms.ClusterType

open Cluster ClusterAlgebra Cluster.SemifieldSeed

universe u v

/-- A cluster algebra is of finite type exactly when its exchange matrix has the exchange type of
a skew-symmetrizable matrix with Cartan counterpart of finite type. -/
theorem isFiniteType_iff_exists_sameExchangeType {P : Type u} [CoefficientSemifield P]
    {F : Type v} [Field F] [Algebra (MonoidAlgebra ℤ P) F] {n : ℕ}
    (S : SemifieldSeed P F (Fin n)) :
    S.IsFiniteType ↔ ∃ B : Matrix (Fin n) (Fin n) ℤ, B.IsSkewSymmetrizable ∧
      SameExchangeType S.B B ∧ B.cartanCounterpart.IsFiniteTypeCartan := by
  constructor
  · intro h
    obtain ⟨T, hT, hf⟩ := (finite_clusterVariables_iff_exists_isFiniteTypeCartan_proved S).1 h
    exact ⟨T.B, T.skewSymmetrizable, ⟨Equiv.refl _, hT.reach_B⟩, hf⟩
  · rintro ⟨B, -, hB, hf⟩
    obtain ⟨e, T, U, hT, hU, rfl⟩ := exists_transports_of_sameExchangeType S hB
    have hfin : T.clusterVariables.Finite := by
      rw [← hU.clusterVariables_eq]
      exact finite_clusterVariables_of_isFiniteTypeCartan U hf
    rw [← hT.image_clusterVariables] at hfin
    simpa [SemifieldSeed.IsFiniteType] using hfin

end StandardForms.ClusterType
