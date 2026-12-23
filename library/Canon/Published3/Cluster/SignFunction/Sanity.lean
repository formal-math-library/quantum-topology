import Canon.Published3.Cluster.BipartiteSeed
import Canon.Published3.Cluster.SignFunction
import Canon.QuantumGroup.HernandezLeclerc.Category
import Mathlib.Algebra.Ring.NegOnePow
import Mathlib.Combinatorics.SimpleGraph.Bipartite

/-!
# Tests for the sign function of a bipartition
-/

namespace Published3.Cluster.SignFunctionSanity

open QuantumGroup.QuantumAffine

variable {I : Type*} (P : Set I) [DecidablePred (· ∈ P)]

/-- Type `A₂` with the printed choice `I₊ = {1}`. -/
theorem signFunction_A_two : signFunction ({0} : Set (Fin 2)) = ![1, -1] := by
  ext i
  fin_cases i <;> simp [signFunction]

/-- The signs `ε_i = (-1) ^ ξ_i` of Hernandez and Leclerc, for the numbers `ξ_i`, which are `0` on
`I₀` and `1` on `I₁`. -/
theorem signFunction_eq_negOnePow [DecidableEq I] (I₀ : Finset I) (i : I) :
    signFunction (I₀ : Set I) i = (bipartiteHeight I₀ i).negOnePow := by
  by_cases h : i ∈ I₀ <;> simp [signFunction, bipartiteHeight, h]

/-- When the names of the parts are exchanged, all signs change. -/
theorem signFunction_compl [DecidablePred (· ∈ Pᶜ)] (i : I) :
    signFunction Pᶜ i = -signFunction P i := by
  by_cases h : i ∈ P <;> simp [signFunction, h]

/-- The parts have no inner edges exactly when the ends of every edge have opposite signs. -/
theorem isBipartiteWith_iff (G : SimpleGraph I) :
    G.IsBipartiteWith P Pᶜ ↔ ∀ i j, G.Adj i j → signFunction P j = -signFunction P i := by
  constructor
  · intro h i j hij
    rcases h.mem_of_adj hij with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp_all [signFunction]
  · refine fun h => ⟨disjoint_compl_right, fun i j hij => ?_⟩
    have h1 := h i j hij
    by_cases hi : i ∈ P <;> by_cases hj : j ∈ P <;> simp_all [signFunction]

/-- The exchange matrix `B` is bipartite with this sign function exactly when its positive entries
lie in the rows of `P` and the columns of the other part. -/
theorem isBipartite_signFunction_iff (B : Matrix I I ℤ) :
    IsBipartite B (signFunction P) ↔ ∀ i j, 0 < B i j → i ∈ P ∧ j ∉ P := by
  have h1 (i : I) : signFunction P i = 1 ↔ i ∈ P := by simp [signFunction]
  have h2 (i : I) : signFunction P i = -1 ↔ i ∉ P := by
    by_cases h : i ∈ P <;> simp [signFunction, h]
  simp only [IsBipartite, h1, h2]

end Published3.Cluster.SignFunctionSanity
