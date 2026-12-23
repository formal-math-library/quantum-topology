import Canon.Lemmas.QuantumGroup.FinitePoints
import Canon.Published.CompactQuantumGroup.CorepMatrix
import Canon.Published.CompactQuantumGroup.Slice
import Canon.QuantumGroup.Woronowicz

/-!
# Tests of corepresentation matrices

Over the functions on a finite group the corepresentation matrices are the matrix-valued
homomorphisms.  The unitary ones are those of the official notion.
-/

noncomputable section

open scoped TensorProduct CStarAlgebra
open CStarMinTensor FinitePoints

universe u

namespace Published.CompactQuantumGroup.CorepMatrixSanity

variable {A : Type u} [CStarAlgebra A] {Δ : A →⋆ₐ[ℂ] CStarMinTensor A A}

/-- The unitary corepresentation matrices are the finite-dimensional unitary corepresentations. -/
theorem isUnitaryCorepMatrix_iff {n : ℕ} (v : Matrix (Fin n) (Fin n) A) :
    CompactMatrixQuantumGroup.IsUnitaryCorepMatrix Δ v ↔
      v ∈ unitary (Matrix (Fin n) (Fin n) A) ∧ IsCorepMatrix Δ v :=
  ⟨fun h => ⟨h.mem_unitary, h.comul_apply⟩, fun h => ⟨h.1, h.2⟩⟩

/-- The fundamental matrix of a compact matrix quantum group is a corepresentation. -/
theorem isCorepMatrix_fundamental {n : ℕ} {u : Matrix (Fin n) (Fin n) A}
    (h : IsCompactMatrixQuantumGroup Δ u) : IsCorepMatrix Δ u := h.comul_apply

/-- The identity matrix is a corepresentation, a sum of trivial ones. -/
theorem isCorepMatrix_one {ι : Type*} [Fintype ι] [DecidableEq ι] :
    IsCorepMatrix Δ (1 : Matrix ι ι A) := fun i j => by
  by_cases h : i = j
  · subst h
    rw [Matrix.one_apply_eq, map_one, Finset.sum_eq_single i]
    · rw [Matrix.one_apply_eq, tmul_one_one]
    · intro k _ hk
      simp [tmul, Matrix.one_apply_ne hk]
    · simp
  · rw [Matrix.one_apply_ne h, map_zero, eq_comm]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hk : i = k
    · subst hk
      simp [tmul, Matrix.one_apply_ne h]
    · simp [tmul, Matrix.one_apply_ne hk]

/-- Twice the identity is not a corepresentation. -/
theorem not_isCorepMatrix_two [Nontrivial A] :
    ¬IsCorepMatrix Δ (fun _ _ => 2 : Matrix (Fin 1) (Fin 1) A) := fun h => by
  obtain ⟨φ, hφ, -⟩ := CStarAlgebra.exists_state_apply_star_mul_self (1 : A)
  have h2 : (2 : A) = (2 : ℂ) • 1 := by rw [two_smul, one_add_one_eq_two]
  have h' := congrArg (prodDual φ φ) (h 0 0)
  rw [Fin.sum_univ_one, prodDual_tmul, h2, map_smul, map_one, ← tmul_one_one, map_smul, map_smul,
    prodDual_tmul, hφ.map_one] at h'
  norm_num at h'

variable {M : Type} [Fintype M] [DecidableEq M]

/-- Over the functions on a finite set with an operation the corepresentation matrices are the
matrix-valued functions that respect it. -/
theorem isCorepMatrix_comul_iff {ι : Type*} [Fintype ι] (op : M → M → M) (v : Matrix ι ι (M → ℂ)) :
    IsCorepMatrix (comul op) v ↔
      ∀ x y, v.map (fun f => f (op x y)) = v.map (fun f => f x) * v.map fun f => f y := by
  constructor
  · intro h x y
    ext i j
    have h' := congrArg (prodDual (ContinuousLinearMap.proj x : StrongDual ℂ (M → ℂ))
      (ContinuousLinearMap.proj y)) (h i j)
    change prodDual _ _ (∑ x, ∑ y, v i j (op x y) • tmul (e x) (e y)) = _ at h'
    simpa [e, Pi.single_apply, Matrix.mul_apply] using h'
  · intro h i j
    change ∑ x, ∑ y, v i j (op x y) • tmul (e x) (e y) = _
    have h' : ∀ x y, v i j (op x y) = ∑ k, v i k x * v k j y := fun x y => by
      simpa [Matrix.mul_apply] using congrFun (congrFun (h x y) i) j
    have h'' : ∀ k, tmul (v i k) (v k j) = ∑ x, ∑ y, (v i k x * v k j y) • tmul (e x) (e y) := by
      intro k
      conv_lhs => rw [eq_sum_smul_e (v i k), eq_sum_smul_e (v k j)]
      simp only [tmul, TensorProduct.sum_tmul, TensorProduct.tmul_sum, map_sum, mul_smul,
        TensorProduct.smul_tmul, TensorProduct.tmul_smul, map_smul, Finset.smul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => smul_comm _ _ _
    simp only [h', h'', Finset.sum_smul]
    rw [Finset.sum_comm (s := (Finset.univ : Finset ι))]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_comm

/-- The permutation matrices of `n` points, as functions of the permutation. -/
def permMatrix (n : ℕ) : Matrix (Fin n) (Fin n) (Equiv.Perm (Fin n) → ℂ) :=
  fun i j g => if g j = i then 1 else 0

/-- Example: the permutation representation of the symmetric group. -/
theorem isCorepMatrix_permMatrix (n : ℕ) :
    IsCorepMatrix (comul fun g h : Equiv.Perm (Fin n) => g * h) (permMatrix n) := by
  refine (isCorepMatrix_comul_iff _ _).2 fun g h => ?_
  ext i j
  simp [permMatrix, Matrix.mul_apply]
  rfl

/-- Non-example: the transposed permutation matrices multiply in the wrong order. -/
theorem not_isCorepMatrix_transpose_permMatrix :
    ¬IsCorepMatrix (comul fun g h : Equiv.Perm (Fin 3) => g * h) (permMatrix 3).transpose := by
  intro h
  have h' := congrFun (congrFun
    ((isCorepMatrix_comul_iff _ _).1 h (Equiv.swap 0 1) (Equiv.swap 1 2)) 0) 1
  have h1 : (Equiv.swap 0 1 * Equiv.swap 1 2 : Equiv.Perm (Fin 3)) 0 = 1 := by decide
  simp [permMatrix, Matrix.mul_apply, Fin.sum_univ_three, h1] at h'

end Published.CompactQuantumGroup.CorepMatrixSanity

end
