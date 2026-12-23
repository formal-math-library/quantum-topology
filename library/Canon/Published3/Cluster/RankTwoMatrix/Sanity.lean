import Canon.Cluster.CartanCounterpart
import Canon.Cluster.FieldSeedMutationAt
import Canon.Published3.Cluster.RankTwoMatrix
import Mathlib.LinearAlgebra.Matrix.Cartan
import Mathlib.Tactic

/-!
# Tests for the exchange matrices of rank two

Mutation at either index leads from the matrix of a vertex to that of the next vertex and to that
of the vertex before, which are equal. The Cartan counterpart is that of the rank two root system,
of type `A₂` for `b = c = 1`, and the cluster variables satisfy the exchange relations
`y₀ y₂ = y₁ ^ b + 1` and `y₁ y₃ = y₂ ^ c + 1`.
-/

namespace Published3.Cluster.RankTwoMatrix.Sanity

open _root_.Cluster Matrix

/-- Value. The matrices of type `A₂` at the vertices `0` and `1`, and the matrix of type `G₂` at the
vertex `0`. -/
theorem values : rankTwoMatrix 1 1 0 = !![0, 1; -1, 0] ∧ rankTwoMatrix 1 1 1 = !![0, -1; 1, 0] ∧
    rankTwoMatrix 3 1 0 = !![0, 3; -1, 0] := by
  decide

/-- Property. The mutation of the matrix of a vertex, at either index, is the matrix of the next
vertex, and the matrix of the vertex before it. -/
theorem matrixMutation_eq (b c : ℕ) (m : ℤ) (i : Fin 2) :
    matrixMutation id (rankTwoMatrix b c m) i = rankTwoMatrix b c (m + 1) ∧
      matrixMutation id (rankTwoMatrix b c m) i = rankTwoMatrix b c (m - 1) := by
  have h : matrixMutation id (rankTwoMatrix b c m) i = -rankTwoMatrix b c m := by
    ext j k
    rcases Int.even_or_odd m with hm | hm <;> fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp [matrixMutation, rankTwoMatrix, Int.negOnePow_even, Int.negOnePow_odd, hm, mul_comm]
  rw [h]
  constructor <;> simp [rankTwoMatrix, Int.negOnePow_succ, Int.negOnePow_sub]

/-- Property. All matrices of the cluster algebra have the same Cartan counterpart, with the entries
`-b` and `-c` off the diagonal. -/
theorem cartanCounterpart_eq (b c : ℕ) (m : ℤ) :
    (rankTwoMatrix b c m).cartanCounterpart = !![2, -(b : ℤ); -c, 2] := by
  ext i j
  rcases Int.even_or_odd m with h | h <;> fin_cases i <;> fin_cases j <;>
    simp [cartanCounterpart, rankTwoMatrix, Int.negOnePow_even, Int.negOnePow_odd, h]

/-- Example. For `b = c = 1` the cluster algebra has the type `A₂`, for `b = 3` and `c = 1` the type
`G₂`. -/
theorem cartan_type (m : ℤ) :
    (rankTwoMatrix 1 1 m).cartanCounterpart = CartanMatrix.A 2 ∧
      (rankTwoMatrix 3 1 m).cartanCounterpart = CartanMatrix.G₂ := by
  rw [cartanCounterpart_eq, cartanCounterpart_eq]
  decide

/-- Property. The diagonal matrix with the entries `c` and `b` makes every matrix of the cluster
algebra skew-symmetric. -/
theorem skewSymmetrizable (b c : ℕ) (m : ℤ) :
    (diagonal ![(c : ℤ), b] * rankTwoMatrix b c m).transpose =
      -(diagonal ![(c : ℤ), b] * rankTwoMatrix b c m) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rankTwoMatrix, diagonal_mul, Units.smul_def] <;> ring

/-- Property. The exchange relations of the source at the vertex `1` with the cluster `y₁, y₂`:
`y₁ y₃ = y₂ ^ c + 1` and `y₀ y₂ = y₁ ^ b + 1`. -/
theorem exchange_relations {F : Type*} [Field F] (b c : ℕ) {y₁ y₂ : F} (h₁ : y₁ ≠ 0)
    (h₂ : y₂ ≠ 0) :
    y₁ * (SkewSymmetrizableSeed.mutationAt (ex := Finset.univ) ⟨0, Finset.mem_univ _⟩ ![y₁, y₂]
      ((rankTwoMatrix b c 1).submatrix id Subtype.val)).1 0 = y₂ ^ c + 1 ∧
    y₂ * (SkewSymmetrizableSeed.mutationAt (ex := Finset.univ) ⟨1, Finset.mem_univ _⟩ ![y₁, y₂]
      ((rankTwoMatrix b c 1).submatrix id Subtype.val)).1 1 = y₁ ^ b + 1 := by
  constructor <;>
    simp [SkewSymmetrizableSeed.mutationAt, rankTwoMatrix, h₁, h₂, mul_div_cancel₀, add_comm]

end Published3.Cluster.RankTwoMatrix.Sanity
