import Canon.Cluster.ExchangeMatrix
import Canon.Lemmas.Links.Cluster.EulerCoordinates
import Canon.Lemmas.RootSystem.SmallRank
import Canon.Published.Cluster.CMatrixFrame
import Canon.Published.Cluster.CVectorMutation
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Tests for the Euler conditions on c-vectors

* In every type the unit vectors, the c-vectors of the initial seed, satisfy the conditions with the
  initial exchange matrix.
* In the types `A₂`, `B₂` and `G₂` the matrices that satisfy the conditions are, up to a permutation
  of the indices, exactly those of the 5, 6 or 8 seeds that mutation gives.
-/

namespace Published.Cluster.CMatrixFrameSanity

open QuantumGroup CartanDatum RootSystem _root_.Cluster

section General

variable {I : Type*} [LinearOrder I] (A : CartanDatum I)

/-- The exchange matrix of the initial seed. -/
def initial : Matrix I I ℤ :=
  Matrix.of fun i j => if i < j then -A.cartan i j else if j < i then A.cartan i j else 0

variable [Fintype I]

/-- The Euler form on simple roots. -/
theorem eulerForm_single (i j : I) :
    eulerForm A (Pi.single i 1) (Pi.single j 1) =
      if i = j then (A.d i : ℤ) else if j < i then A.d i * A.cartan i j else 0 := by
  simp [eulerForm, eulerMatrix, pairing]

/-- The unit vectors satisfy the conditions with the initial exchange matrix. -/
theorem isCMatrixFrame_one : IsCMatrixFrame A (initial A) 1 := by
  have hc (i : I) : (1 : Matrix I I ℤ).col i = Pi.single i 1 := by
    ext j
    simp [Matrix.one_apply, Pi.single_apply, eq_comm]
  have hneg (i : I) : ¬ (Pi.single i 1 : I → ℤ) ≤ 0 := fun h => by simpa using h i
  have hd (i : I) : (0 : ℤ) < A.d i := by exact_mod_cast A.d_pos i
  constructor
  · intro j
    rw [hc]
    exact A.single_mem_roots j
  · rw [show (1 : Matrix I I ℤ).col = fun i => Pi.single i 1 from funext hc]
    exact Pi.linearIndependent_single_one I ℤ
  · intro i j _ h
    rw [hc] at h
    exact absurd h (hneg j)
  · intro i j hij _
    rw [hc, hc, eulerForm_single, if_neg hij]
    split_ifs
    · exact mul_nonpos_of_nonneg_of_nonpos (hd i).le (A.cartan_nonpos i j hij)
    · exact le_rfl
  · intro i h
    refine lt_irrefl i (Relation.transGen_minimal (r' := (· > ·)) (fun j l hjl => ?_) i i h)
    by_contra hlt
    rw [hc, hc, eulerForm_single, if_neg hjl.1, if_neg hlt] at hjl
    exact hjl.2 rfl
  · intro i j
    rw [hc, hc, eulerForm_single, eulerForm_single, eulerForm_single, if_pos rfl, initial,
      Matrix.of_apply]
    rcases lt_trichotomy i j with h | rfl | h
    · simp [h, h.ne, h.ne', h.not_gt, A.symm i j]
    · simp
    · simp [h, h.ne, h.ne', h.not_gt]

end General

section RankTwo

variable (A : CartanDatum (Fin 2))

/-- The Euler form in rank two, in coordinates. -/
def euler (x y : Fin 2 → ℤ) : ℤ :=
  A.d 0 * (x 0 * y 0) + A.d 1 * (x 1 * y 1) + A.d 1 * A.cartan 1 0 * (x 1 * y 0)

/-- The coordinates of the Euler form. -/
theorem eulerForm_eq (x y : Fin 2 → ℤ) : eulerForm A x y = euler A x y := by
  simp [eulerForm, eulerMatrix, pairing, euler, Matrix.toBilin'_apply, Fin.sum_univ_two]
  ring

/-- The conditions in rank two, apart from the columns being roots, in coordinates. -/
def Good (B C : Matrix (Fin 2) (Fin 2) ℤ) : Prop :=
  C.det ≠ 0 ∧
    (∀ i j, (∀ l, 0 ≤ C.col i l) → (∀ l, C.col j l ≤ 0) → euler A (C.col i) (C.col j) = 0) ∧
    (∀ i j, i ≠ j → ((∀ l, 0 ≤ C.col i l) ∧ (∀ l, 0 ≤ C.col j l) ∨
      (∀ l, C.col i l ≤ 0) ∧ ∀ l, C.col j l ≤ 0) → euler A (C.col i) (C.col j) ≤ 0) ∧
    (euler A (C.col 0) (C.col 1) = 0 ∨ euler A (C.col 1) (C.col 0) = 0) ∧
    ∀ i j, euler A (C.col i) (C.col i) * B i j =
      euler A (C.col i) (C.col j) - euler A (C.col j) (C.col i)

instance (B C : Matrix (Fin 2) (Fin 2) ℤ) : Decidable (Good A B C) := by
  unfold Good
  infer_instance

/-- The conditions in coordinates. -/
theorem isCMatrixFrame_iff (B C : Matrix (Fin 2) (Fin 2) ℤ) :
    IsCMatrixFrame A B C ↔ (∀ j, C.col j ∈ A.roots) ∧ Good A B C := by
  simp only [Good, ← eulerForm_eq]
  constructor
  · intro h
    refine ⟨h.mem_roots, (linearIndependent_col_iff C).1 h.linearIndependent, h.euler_eq_zero,
      h.euler_nonpos, ?_, h.exchange⟩
    by_contra hn
    rw [not_or] at hn
    exact h.acyclic 0 (.tail (.single ⟨by decide, hn.1⟩) ⟨by decide, hn.2⟩)
  · rintro ⟨hr, h1, h2, h3, h4, h5⟩
    refine ⟨hr, (linearIndependent_col_iff C).2 h1, h2, h3,
      not_transGen_two (fun i h => h.1 rfl) fun h => ?_, h5⟩
    exact h4.elim h.1.2 h.2.2

/-- The exchange matrices and the c-vectors obtained from the initial seed by mutating alternately
at the two indices. -/
def seeds : ℕ → Matrix (Fin 2) (Fin 2) ℤ × Matrix (Fin 2) (Fin 2) ℤ
  | 0 => (initial A, 1)
  | n + 1 => (matrixMutation id (seeds n).1 (Fin.ofNat 2 n),
      (mutateCVectors (seeds n).1.transpose (seeds n).2.transpose (Fin.ofNat 2 n)).transpose)

/-- The exchange matrix that the last condition gives for a matrix `C`. -/
def exchangeOf (C : Matrix (Fin 2) (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j => (euler A (C.col i) (C.col j) - euler A (C.col j) (C.col i)) /
    euler A (C.col i) (C.col i)

/-- The comparison with the seeds in rank two is a finite check when the roots are known. -/
theorem isCMatrixFrame_iff_of_list (L : List (Fin 2 → ℤ)) (hL : ∀ β, β ∈ A.roots ↔ β ∈ L) (N : ℕ)
    (h1 : ∀ n < N, ∀ σ : Equiv.Perm (Fin 2), (∀ j, (seeds A n).2.col (σ j) ∈ L) ∧
      Good A ((seeds A n).1.submatrix σ σ) ((seeds A n).2.submatrix id σ))
    (h2 : ∀ x ∈ L, ∀ y ∈ L, euler A x x ≠ 0 ∧
      (Good A (exchangeOf A (Matrix.of fun i j => ![x, y] j i)) (Matrix.of fun i j => ![x, y] j i) →
        ∃ n < N, ∃ σ : Equiv.Perm (Fin 2),
          exchangeOf A (Matrix.of fun i j => ![x, y] j i) = (seeds A n).1.submatrix σ σ ∧
          (Matrix.of fun i j => ![x, y] j i) = (seeds A n).2.submatrix id σ))
    (B C : Matrix (Fin 2) (Fin 2) ℤ) :
    IsCMatrixFrame A B C ↔ ∃ n < N, ∃ σ : Equiv.Perm (Fin 2),
      B = (seeds A n).1.submatrix σ σ ∧ C = (seeds A n).2.submatrix id σ := by
  rw [isCMatrixFrame_iff]
  constructor
  · rintro ⟨hr, hg⟩
    have hC : C = Matrix.of fun i j => ![C.col 0, C.col 1] j i := by
      ext i j
      fin_cases j <;> rfl
    have hB : B = exchangeOf A C := by
      ext i j
      have hi : euler A (C.col i) (C.col i) ≠ 0 := (h2 _ ((hL _).1 (hr i)) _ ((hL _).1 (hr i))).1
      exact (Int.ediv_eq_of_eq_mul_right hi (hg.2.2.2.2 i j).symm).symm
    have h := (h2 _ ((hL _).1 (hr 0)) _ ((hL _).1 (hr 1))).2
    rw [← hC, ← hB] at h
    exact h hg
  · rintro ⟨n, hn, σ, rfl, rfl⟩
    exact ⟨fun j => (hL _).2 ((h1 n hn σ).1 j), (h1 n hn σ).2⟩

/-- In type `A₂` the conditions describe the five seeds. -/
theorem isCMatrixFrame_typeA_two_iff (B C : Matrix (Fin 2) (Fin 2) ℤ) :
    IsCMatrixFrame (typeA 2) B C ↔ ∃ n < 5, ∃ σ : Equiv.Perm (Fin 2),
      B = (seeds (typeA 2) n).1.submatrix σ σ ∧ C = (seeds (typeA 2) n).2.submatrix id σ :=
  isCMatrixFrame_iff_of_list _ _ mem_roots_typeA2 5 (by decide +kernel) (by decide +kernel) B C

/-- In type `B₂` the conditions describe the six seeds. -/
theorem isCMatrixFrame_typeB2_iff (B C : Matrix (Fin 2) (Fin 2) ℤ) :
    IsCMatrixFrame typeB2 B C ↔ ∃ n < 6, ∃ σ : Equiv.Perm (Fin 2),
      B = (seeds typeB2 n).1.submatrix σ σ ∧ C = (seeds typeB2 n).2.submatrix id σ :=
  isCMatrixFrame_iff_of_list _ _ mem_roots_typeB2 6 (by decide +kernel) (by decide +kernel) B C

/-- In type `G₂` the conditions describe the eight seeds. -/
theorem isCMatrixFrame_typeG2_iff (B C : Matrix (Fin 2) (Fin 2) ℤ) :
    IsCMatrixFrame typeG2 B C ↔ ∃ n < 8, ∃ σ : Equiv.Perm (Fin 2),
      B = (seeds typeG2 n).1.submatrix σ σ ∧ C = (seeds typeG2 n).2.submatrix id σ :=
  isCMatrixFrame_iff_of_list _ _ mem_roots_typeG2 8 (by decide +kernel) (by decide +kernel) B C

/-- In type `A₂` the negatives of the unit vectors satisfy the conditions. -/
theorem isCMatrixFrame_typeA_two_neg :
    IsCMatrixFrame (typeA 2) !![0, 1; -1, 0] !![-1, 0; 0, -1] :=
  (isCMatrixFrame_iff _ _ _).2 ⟨fun j => (mem_roots_typeA2 _).2 (by revert j; decide), by decide⟩

/-- In type `A₂` the columns `-α₂` and `α₁` satisfy the conditions. -/
theorem isCMatrixFrame_typeA_two_mixed :
    IsCMatrixFrame (typeA 2) !![0, 1; -1, 0] !![0, 1; -1, 0] :=
  (isCMatrixFrame_iff _ _ _).2 ⟨fun j => (mem_roots_typeA2 _).2 (by revert j; decide), by decide⟩

/-- The columns `α₂` and `-α₁` do not satisfy them: the Euler form takes the value `1` there. -/
theorem not_isCMatrixFrame_typeA_two_mixed :
    ¬ IsCMatrixFrame (typeA 2) !![0, 1; -1, 0] !![0, -1; 1, 0] := fun h =>
  absurd ((isCMatrixFrame_iff _ _ _).1 h).2 (by decide)

/-- The doubles of the unit vectors do not satisfy them, since they are not roots. -/
theorem not_isCMatrixFrame_typeA_two_double :
    ¬ IsCMatrixFrame (typeA 2) !![0, 1; -1, 0] !![2, 0; 0, 2] := fun h =>
  absurd ((mem_roots_typeA2 _).1 (h.mem_roots 0)) (by decide)

end RankTwo

/-- In rank four there are four positive real roots that fail the condition on cycles, and only this
condition. -/
theorem not_isCMatrixFrame_star : ¬ IsCMatrixFrame star
    !![0, -2, -4, -4; 2, 0, 0, 0; 4, 0, 0, 0; 4, 0, 0, 0]
    !![1, 1, 2, 2; 0, 1, 0, 2; 0, 1, 2, 0; 2, 0, 1, 1] := fun h =>
  h.acyclic 2 (.tail (.single (b := 3) ⟨by decide, by rw [eulerForm_apply]; decide⟩)
    ⟨by decide, by rw [eulerForm_apply]; decide⟩)

end Published.Cluster.CMatrixFrameSanity
