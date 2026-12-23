/-
Tests for quantum matrices.
-/
import Canon.Lemmas.QuantumMatrix.Basic
import Canon.Published2.QuantumMatrix.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
# Tests for quantum matrices

The six relations of a `2 × 2` matrix, which determine the quantum matrices of every size, the
quantum plane, the classical case, the diagonal matrices, a quantum matrix whose entries do not
commute, matrices that are not quantum matrices, products of quantum matrices, and the relations
that the lemmas of the library use.
-/

namespace Published2.QuantumMatrix.BasicSanity

open QuantumGroup
open scoped TensorProduct

universe u v

variable {R : Type u} [CommRing R] {q : Rˣ} {m n : ℕ} {B : Type v} [Ring B] [Algebra R B]

/-- Value. The six relations of a quantum `2 × 2` matrix. -/
theorem isQuantumMatrix_two_iff (a b c d : B) :
    IsQuantumMatrix q !![a, b; c, d] ↔
      b * a = (q : R) • (a * b) ∧ d * c = (q : R) • (c * d) ∧ c * a = (q : R) • (a * c) ∧
        d * b = (q : R) • (b * d) ∧ b * c = c * b ∧
        d * a - a * d = ((q : R) - ↑q⁻¹) • (b * c) := by
  constructor
  · intro h
    have h01 : (0 : Fin 2) < 1 := Fin.zero_lt_one
    exact ⟨h.row 0 h01, h.row 1 h01, h.column 0 h01, h.column 1 h01, h.antidiagonal h01 h01,
      h.diagonal h01 h01⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [Fin.forall_fin_two, *]

/-- Property. A matrix with at least two rows and two columns is a quantum matrix exactly when each
of its `2 × 2` submatrices is one. -/
theorem isQuantumMatrix_iff_submatrix (X : Matrix (Fin (m + 2)) (Fin (n + 2)) B) :
    IsQuantumMatrix q X ↔
      ∀ i j k l, i < j → k < l → IsQuantumMatrix q !![X i k, X i l; X j k, X j l] := by
  simp only [isQuantumMatrix_two_iff]
  constructor
  · exact fun h i j k l hij hkl => ⟨h.row i hkl, h.row j hkl, h.column k hij, h.column l hij,
      h.antidiagonal hij hkl, h.diagonal hij hkl⟩
  · intro h
    have other {n : ℕ} (i : Fin (n + 2)) : i < Fin.last _ ∨ 0 < i := by
      rcases eq_or_ne i 0 with rfl | hi
      exacts [Or.inl Fin.last_pos, Or.inr (Fin.pos_iff_ne_zero.2 hi)]
    refine ⟨fun i k l hkl => ?_, fun {i j} k hij => ?_,
      fun hij hkl => (h _ _ _ _ hij hkl).2.2.2.2.1, fun hij hkl => (h _ _ _ _ hij hkl).2.2.2.2.2⟩
    · rcases other i with hi | hi
      exacts [(h _ _ _ _ hi hkl).1, (h _ _ _ _ hi hkl).2.1]
    · rcases other k with hk | hk
      exacts [(h _ _ _ _ hij hk).2.2.1, (h _ _ _ _ hij hk).2.2.2.1]

/-- Value. A row of two entries is a quantum matrix exactly when it is a point of the quantum
plane. -/
theorem isQuantumMatrix_row_iff (x y : B) :
    IsQuantumMatrix q !![x, y] ↔ y * x = (q : R) • (x * y) :=
  ⟨fun h => h.row 0 Fin.zero_lt_one, fun h => ⟨by simp [Fin.forall_fin_two, h], by simp, by simp,
    by simp⟩⟩

/-- Value. For `q = 1` a quantum matrix is a matrix whose entries commute. -/
theorem isQuantumMatrix_one_iff (X : Matrix (Fin m) (Fin n) B) :
    IsQuantumMatrix (1 : Rˣ) X ↔ ∀ i j k l, X i k * X j l = X j l * X i k := by
  constructor
  · intro h i j k l
    rcases lt_trichotomy i j with hij | rfl | hij <;> rcases lt_trichotomy k l with hkl | rfl | hkl
    · simpa [sub_eq_zero, eq_comm] using h.diagonal hij hkl
    · simpa [eq_comm] using h.column k hij
    · exact h.antidiagonal hij hkl
    · simpa [eq_comm] using h.row i hkl
    · rfl
    · simpa using h.row i hkl
    · exact (h.antidiagonal hij hkl).symm
    · simpa using h.column k hij
    · simpa [sub_eq_zero] using h.diagonal hij hkl
  · intro h
    exact ⟨fun i k l _ => by simp [h i i l k], fun k _ => by simp [h _ _ k k],
      fun _ _ => h _ _ _ _, fun {i j k l} _ _ => by simp [h j i l k]⟩

/-- Link. The relations are those that the lemmas of the library use for `O_q(SL_n)`. -/
theorem isQuantumMatrix_iff (X : Matrix (Fin n) (Fin n) B) :
    IsQuantumMatrix q X ↔ IsQMatrix q fun i j => X i j := by
  constructor
  · intro h
    refine ⟨fun i k l => h.row i, fun i j k => h.column k, fun i j k l => h.antidiagonal,
      fun i j k l hij hkl => ?_⟩
    linear_combination (norm := module) -h.diagonal hij hkl
  · intro h
    refine ⟨h.row, fun k hij => h.col hij k, h.anti, fun hij hkl => ?_⟩
    rw [h.diag hij hkl]
    module

/-- Example. A diagonal matrix whose entries commute is a quantum matrix for every `q`. -/
theorem isQuantumMatrix_diagonal (d : Fin n → B) (hd : ∀ i j, d i * d j = d j * d i) :
    IsQuantumMatrix q (Matrix.diagonal d) :=
  (isQuantumMatrix_iff _).2 (isQMatrix_diagonal q d hd)

/-- Example. A quantum matrix for `q = 2` with rational `3 × 3` matrices as entries.  Both sides of
each relation are different from `0`. -/
theorem isQuantumMatrix_example :
    IsQuantumMatrix (Units.mk0 (2 : ℚ) two_ne_zero)
      !![!![1, 0, 0; 0, 2, 0; 0, 0, 4], !![(0 : ℚ), 1, 0; 0, 0, 1; 0, 0, 0];
        !![0, 1, 0; 0, 0, 1; 0, 0, 0], !![4, 0, 1 / 2; 0, 2, 0; 0, 0, 1]] := by
  rw [isQuantumMatrix_two_iff]
  decide +kernel

/-- Non-example. The rational matrix with all entries `1` is not a quantum matrix for `q = 2`. -/
theorem not_isQuantumMatrix_ones :
    ¬ IsQuantumMatrix (Units.mk0 (2 : ℚ) two_ne_zero) !![(1 : ℚ), 1; 1, 1] := by
  rw [isQuantumMatrix_two_iff]
  norm_num

/-- Property. The product of two quantum matrices, the entries of the first commuting with those
of the second, is a quantum matrix. -/
theorem isQuantumMatrix_tmul {C : Type v} [Ring C] [Algebra R C] {X : Matrix (Fin n) (Fin n) B}
    {Y : Matrix (Fin n) (Fin n) C} (hX : IsQuantumMatrix q X) (hY : IsQuantumMatrix q Y) :
    IsQuantumMatrix q (Matrix.of fun i j => ∑ k, X i k ⊗ₜ[R] Y k j) :=
  (isQuantumMatrix_iff _).2 (((isQuantumMatrix_iff X).1 hX).tmul ((isQuantumMatrix_iff Y).1 hY))

end Published2.QuantumMatrix.BasicSanity
