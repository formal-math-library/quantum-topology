/-
Tests of compatible pairs.
-/
import Canon.Cluster.QuantumSeed
import Canon.Published3.Cluster.CompatiblePair
import Canon.RingTheory.ClusterAlgebra.CompatiblePair.Sanity
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Compatible pairs, tested

* Example 3.2 of Berenstein and Zelevinsky, of the coordinate ring of `SL₃`, is a compatible pair
  with the four diagonal entries `2`.
* The zero matrix is compatible with no exchange matrix that has a column.
* The columns of the exchange matrix of a compatible pair are linearly independent.
* The two matrices of a quantum seed are a compatible pair, and the integers `D i` of the seed are
  the diagonal entries.
* With the other sign, they are the compatible pairs `Matrix.IsCompatiblePair`.
-/

namespace Published3.QuantumSeedSanity

open Matrix QuantumSeed

/-! ### The example of `SL₃` -/

/-- The exchange matrix of Example 3.2 of Berenstein and Zelevinsky, with rows `0, ..., 7` and
columns `2, 3, 4, 5`. -/
def exampleB : Matrix (Fin 8) ({2, 3, 4, 5} : Finset (Fin 8)) ℤ :=
  Matrix.of fun i j =>
    !![0, 0, -1, 0, 0, 0, 0, 0;
      0, 0, 1, -1, 0, 0, 0, 0;
      0, 0, 0, 1, -1, 0, 0, 0;
      0, 0, -1, 0, 1, -1, 0, 0;
      0, 0, 1, -1, 0, 1, 0, 0;
      0, 0, 0, 1, -1, 0, 0, 0;
      0, 0, 0, -1, 0, 1, 0, 0;
      0, 0, 0, 0, 0, -1, 0, 0] i j

/-- The matrix `Λ` of Example 3.2 of Berenstein and Zelevinsky. -/
def exampleΛ : Matrix (Fin 8) (Fin 8) ℤ :=
  !![0, 0, -1, -1, -1, 0, 0, 0;
    0, 0, 0, -1, -1, -1, 0, 0;
    1, 0, 0, 0, -1, 0, 1, 0;
    1, 1, 0, 0, 0, 0, 1, 1;
    1, 1, 1, 0, 0, 1, 1, 1;
    0, 1, 0, 0, -1, 0, 0, 1;
    0, 0, -1, -1, -1, 0, 0, 0;
    0, 0, 0, -1, -1, -1, 0, 0]

/-- In the example all the diagonal entries are `2`. -/
theorem compatDiagonal_example : ∀ j, compatDiagonal exampleB (-exampleΛ) j = 2 := by
  decide

/-- The example is a compatible pair. -/
theorem isCompatiblePair_example : IsCompatiblePair exampleB (-exampleΛ) := by
  have h : ∀ i j, exampleΛ i j + exampleΛ j i = 0 := by decide
  refine ⟨fun i j => ?_, fun j => ⟨?_, ?_⟩⟩
  · have := h i j
    rw [neg_apply, neg_apply]
    omega
  · rw [compatDiagonal_example]
    exact two_pos
  · revert j
    decide

/-! ### Compatible pairs -/

variable {ι : Type*} [Fintype ι] {ex : Finset ι}

/-- The zero matrix is not compatible with an exchange matrix that has a column. -/
theorem not_isCompatiblePair_zero (B : Matrix ι ex ℤ) (j : ex) : ¬ IsCompatiblePair B 0 := by
  intro h
  have h2 := (h.2 j).1
  rw [compatDiagonal, Matrix.zero_mul, Matrix.zero_apply] at h2
  exact lt_irrefl _ h2

/-- The sign counts: with the index `0` exchangeable and `1` frozen, the product of this matrix with
the column `(0, 1)` is `(-1, 0)`, and the pair is not compatible. -/
theorem not_isCompatiblePair_neg :
    ¬ IsCompatiblePair (ex := {(0 : Fin 2)}) (of fun i _ => ![0, 1] i) !![0, -1; 1, 0] := by
  intro h
  have h2 := (h.2 ⟨0, by decide⟩).1
  revert h2
  decide

/-- The frozen rows count: with the index `0` exchangeable and `1`, `2` frozen, the product of this
matrix with the column `(0, 1, 0)` is `(1, 0, -1)`, and the pair is not compatible. -/
theorem not_isCompatiblePair_frozen :
    ¬ IsCompatiblePair (ex := {(0 : Fin 3)}) (of fun i _ => ![0, 1, 0] i)
      !![0, 1, 0; -1, 0, 1; 0, -1, 0] := by
  intro h
  have h2 := (h.2 ⟨0, by decide⟩).2 2 (by decide)
  revert h2
  decide

/-- The columns of the exchange matrix of a compatible pair are linearly independent. -/
theorem mulVec_injective {B : Matrix ι ex ℤ} {Λ : Matrix ι ι ℤ} (h : IsCompatiblePair B Λ) :
    Function.Injective B.mulVec := by
  intro x y hxy
  funext j
  have key : ∀ x : ex → ℤ, (Λ *ᵥ (B *ᵥ x)) j = compatDiagonal B Λ j * x j := by
    intro x
    rw [mulVec_mulVec, mulVec, dotProduct, Finset.sum_eq_single j]
    · rfl
    · intro l _ hl
      rw [(h.2 l).2 j fun e => hl (Subtype.ext e.symm), zero_mul]
    · simp
  have h1 := key x
  rw [hxy, key y] at h1
  exact (mul_left_cancel₀ (h.2 j).1.ne' h1).symm

/-- The principal part of the exchange matrix of a compatible pair is skew-symmetrizable: the
product of its row `j` with `d j` is skew-symmetric. -/
theorem compatDiagonal_mul {B : Matrix ι ex ℤ} {Λ : Matrix ι ι ℤ} (h : IsCompatiblePair B Λ)
    (j l : ex) : compatDiagonal B Λ j * B j l = -(compatDiagonal B Λ l * B l j) := by
  have key : ∀ j l : ex, (Bᵀ * (Λ * B)) j l = compatDiagonal B Λ l * B l j := by
    intro j l
    rw [mul_apply, Finset.sum_eq_single (l : ι), mul_comm]
    · rfl
    · intro i _ hi
      rw [(h.2 l).2 i hi, mul_zero]
    · simp
  have hΛ : Λᵀ = -Λ := by
    ext i m
    rw [transpose_apply, neg_apply, h.1]
  have ht : (Bᵀ * (Λ * B))ᵀ = -(Bᵀ * (Λ * B)) := by
    rw [transpose_mul, transpose_mul, transpose_transpose, hΛ, Matrix.mul_assoc, Matrix.neg_mul,
      Matrix.mul_neg]
  have h1 := congrFun (congrFun ht j) l
  rw [transpose_apply, neg_apply, key, key] at h1
  exact h1

section Seed

variable [DecidableEq ι] {k : Type*} [CommRing k] {v : kˣ} {F : Type*} [DivisionRing F]
  [Algebra k F]

/-- The two matrices of a quantum seed are a compatible pair. -/
theorem isCompatiblePair_of_seed (S : Cluster.QuantumSeed v F ex) : IsCompatiblePair S.B S.Λ := by
  obtain ⟨D, hD, h⟩ := S.compatible
  refine ⟨S.Λ_skew, fun j => ⟨?_, fun i hij => ?_⟩⟩
  · rw [compatDiagonal, h, diagonal_mul, of_apply, if_pos rfl, mul_one]
    exact hD j
  · rw [h, diagonal_mul, of_apply, if_neg hij, mul_zero]

/-- The numbers of a quantum seed in its compatibility condition are the diagonal entries, at the
exchangeable indices. -/
theorem compatDiagonal_eq (S : Cluster.QuantumSeed v F ex) (D : ι → ℤ)
    (h : S.Λ * S.B = Matrix.diagonal D *
      Matrix.of fun (i : ι) (j : ex) => if i = j then (1 : ℤ) else 0)
    (j : ex) : compatDiagonal S.B S.Λ j = D j := by
  rw [compatDiagonal, h, diagonal_mul, of_apply, if_pos rfl, mul_one]

end Seed

/-- Comparison. The compatible pairs with the other sign, where the indices are split into the
exchangeable ones `I` and the others `I'`. -/
theorem isCompatiblePair_iff_neg {I I' : Type*} [Fintype I] [Fintype I'] [DecidableEq I]
    [DecidableEq I'] {ex : Finset (I ⊕ I')} (e : ex ≃ I) (he : ∀ j : ex, (j : I ⊕ I') = .inl (e j))
    (Λ : Matrix (I ⊕ I') (I ⊕ I') ℤ) (B : Matrix (I ⊕ I') I ℤ) :
    QuantumSeed.IsCompatiblePair (B.submatrix id e) Λ ↔ Matrix.IsCompatiblePair (-Λ) B := by
  have key (i : I ⊕ I') (j : ex) : (Λ * B.submatrix id e) i j = (Λ * B) i (e j) := rfl
  constructor
  · rintro ⟨hΛ, h⟩
    refine (isCompatiblePair_neg_iff_mul Λ B (Matrix.ext fun i j => hΛ j i)).mpr
      ⟨fun j => (Λ * B) (.inl j) j, fun j => ?_, fun i j => ?_⟩
    · obtain ⟨j, rfl⟩ := e.surjective j
      have := (h j).1
      rwa [compatDiagonal, key, he] at this
    · obtain ⟨j, rfl⟩ := e.surjective j
      split_ifs with hij
      · rw [hij]
      · rw [← key]
        exact (h j).2 i (by rwa [he])
  · intro h
    have hΛ : Λᵀ = -Λ := by rw [← neg_neg Λᵀ, ← transpose_neg, h.transpose_eq_neg, neg_neg]
    obtain ⟨d, hd, hB⟩ := (isCompatiblePair_neg_iff_mul Λ B hΛ).mp h
    refine ⟨fun i j => congrFun (congrFun hΛ j) i, fun j => ⟨?_, fun i hij => ?_⟩⟩
    · rw [compatDiagonal, key, hB, if_pos (he j)]
      exact hd _
    · rw [key, hB, if_neg (by rwa [← he])]

end Published3.QuantumSeedSanity
