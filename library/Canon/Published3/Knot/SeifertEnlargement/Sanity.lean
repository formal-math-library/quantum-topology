import Canon.Published3.Knot.SeifertEnlargement
import Canon.Knot.SeifertAlexander
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.LinearCombination

/-!
# Tests of the elementary enlargements of a Seifert matrix

* All entries of both enlargements; the enlargements of the empty matrix and of a matrix of the
  trefoil.
* The moves of the library's S-equivalence are the unimodular congruences and the two
  enlargements, so that S-equivalence is the least equivalence relation between square integer
  matrices of all sizes that contains these three.
* An enlargement multiplies the Alexander polynomial `det (V - t Vᵀ)` by the unit `t` and keeps
  `det (V - Vᵀ)`.
* The two enlargements differ, and an invertible matrix is not an enlargement.
-/

namespace Published3

open Matrix LaurentPolynomial

variable {n : ℕ}

/-- Property. The entries of the column enlargement: the old matrix, the column `ξ`, a single `1`
in the new block, and zeros. -/
theorem columnEnlargement_apply (V : Matrix (Fin n) (Fin n) ℤ) (ξ : Fin n → ℤ) :
    (∀ i j, columnEnlargement V ξ (Fin.castAdd 2 i) (Fin.castAdd 2 j) = V i j) ∧
    (∀ i, columnEnlargement V ξ (Fin.castAdd 2 i) (Fin.natAdd n 0) = ξ i) ∧
    (∀ i, columnEnlargement V ξ (Fin.castAdd 2 i) (Fin.natAdd n 1) = 0) ∧
    (∀ a j, columnEnlargement V ξ (Fin.natAdd n a) (Fin.castAdd 2 j) = 0) ∧
    columnEnlargement V ξ (Fin.natAdd n 0) (Fin.natAdd n 0) = 0 ∧
    columnEnlargement V ξ (Fin.natAdd n 0) (Fin.natAdd n 1) = 1 ∧
    columnEnlargement V ξ (Fin.natAdd n 1) (Fin.natAdd n 0) = 0 ∧
    columnEnlargement V ξ (Fin.natAdd n 1) (Fin.natAdd n 1) = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    intros <;> simp [columnEnlargement, reindex_apply, submatrix_apply]

/-- Property. The entries of the row enlargement: the old matrix, the row `ξ`, a single `1` in the
new block, and zeros. -/
theorem rowEnlargement_apply (V : Matrix (Fin n) (Fin n) ℤ) (ξ : Fin n → ℤ) :
    (∀ i j, rowEnlargement V ξ (Fin.castAdd 2 i) (Fin.castAdd 2 j) = V i j) ∧
    (∀ j, rowEnlargement V ξ (Fin.natAdd n 0) (Fin.castAdd 2 j) = ξ j) ∧
    (∀ j, rowEnlargement V ξ (Fin.natAdd n 1) (Fin.castAdd 2 j) = 0) ∧
    (∀ i a, rowEnlargement V ξ (Fin.castAdd 2 i) (Fin.natAdd n a) = 0) ∧
    rowEnlargement V ξ (Fin.natAdd n 0) (Fin.natAdd n 0) = 0 ∧
    rowEnlargement V ξ (Fin.natAdd n 1) (Fin.natAdd n 0) = 1 ∧
    rowEnlargement V ξ (Fin.natAdd n 0) (Fin.natAdd n 1) = 0 ∧
    rowEnlargement V ξ (Fin.natAdd n 1) (Fin.natAdd n 1) = 0 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := columnEnlargement_apply V.transpose ξ
  exact ⟨fun i j => h1 j i, h2, h3, fun i a => h4 a i, h5, h6, h7, h8⟩

/-- Value. The two enlargements of the empty matrix, the Seifert matrices of a disc with a tube. -/
theorem enlargement_empty :
    columnEnlargement (0 : Matrix (Fin 0) (Fin 0) ℤ) ![] = !![0, 1; 0, 0] ∧
      rowEnlargement (0 : Matrix (Fin 0) (Fin 0) ℤ) ![] = !![0, 0; 1, 0] := by
  decide

/-- Value. The two enlargements by `(2, 3)` of a Seifert matrix of the trefoil. -/
theorem enlargement_trefoil :
    columnEnlargement !![-1, 1; 0, -1] ![2, 3] =
        !![-1, 1, 2, 0; 0, -1, 3, 0; 0, 0, 0, 1; 0, 0, 0, 0] ∧
      rowEnlargement !![-1, 1; 0, -1] ![2, 3] =
        !![-1, 1, 0, 0; 0, -1, 0, 0; 2, 3, 0, 0; 0, 0, 1, 0] := by
  decide

/-- Non-example. The two enlargements of one matrix by one vector differ. -/
theorem columnEnlargement_ne_rowEnlargement (V : Matrix (Fin n) (Fin n) ℤ) (ξ : Fin n → ℤ) :
    columnEnlargement V ξ ≠ rowEnlargement V ξ := by
  intro h
  have h' := congrFun (congrFun h (Fin.natAdd n 0)) (Fin.natAdd n 1)
  rw [(columnEnlargement_apply V ξ).2.2.2.2.2.1, (rowEnlargement_apply V ξ).2.2.2.2.2.2.1] at h'
  exact one_ne_zero h'

/-- Property. The moves of the library's S-equivalence are exactly the congruences by matrices of
determinant `1` or `-1`, the column enlargements and the row enlargements. -/
theorem move_iff (a b : Σ n, Matrix (Fin n) (Fin n) ℤ) :
    IsSEquivalent.Move a b ↔
      (∃ P : Matrix (Fin a.1) (Fin a.1) ℤ, IsUnit P.det ∧ b = ⟨a.1, P.transpose * a.2 * P⟩) ∨
      (∃ ξ, b = ⟨a.1 + 2, columnEnlargement a.2 ξ⟩) ∨
      (∃ ξ, b = ⟨a.1 + 2, rowEnlargement a.2 ξ⟩) := by
  have key : ∀ {n : ℕ} (V : Matrix (Fin n) (Fin n) ℤ) (ξ : Fin n → ℤ),
      (fromBlocks V 0 (of fun i j => ![ξ j, 0] i) !![0, 0; 1, 0]).reindex
        finSumFinEquiv finSumFinEquiv = rowEnlargement V ξ := by
    intro n V ξ
    rw [rowEnlargement, columnEnlargement, reindex_apply, reindex_apply, transpose_submatrix,
      fromBlocks_transpose]
    congr 2
    all_goals first | rfl | decide
  constructor
  · intro h
    cases h with
    | congr V P hP => exact Or.inl ⟨P, hP, rfl⟩
    | column V ξ => exact Or.inr (Or.inl ⟨ξ, rfl⟩)
    | row V ξ => exact Or.inr (Or.inr ⟨ξ, by rw [key]⟩)
  · obtain ⟨n, V⟩ := a
    rintro (⟨P, hP, rfl⟩ | ⟨ξ, rfl⟩ | ⟨ξ, rfl⟩)
    · exact .congr V P hP
    · exact .column V ξ
    · have h := IsSEquivalent.Move.row V ξ
      rwa [key] at h

/-- Property. A matrix is S-equivalent to its enlargements. -/
theorem isSEquivalent_enlargement (V : Matrix (Fin n) (Fin n) ℤ) (ξ : Fin n → ℤ) :
    V.IsSEquivalent (columnEnlargement V ξ) ∧ V.IsSEquivalent (rowEnlargement V ξ) :=
  ⟨.rel _ _ ((move_iff ⟨n, V⟩ _).2 (Or.inr (Or.inl ⟨ξ, rfl⟩))),
    .rel _ _ ((move_iff ⟨n, V⟩ _).2 (Or.inr (Or.inr ⟨ξ, rfl⟩)))⟩

/-- Property. S-equivalence is the least equivalence relation between square integer matrices of
all sizes that contains the unimodular congruences and the two enlargements: two matrices are
S-equivalent exactly when every such relation relates them. -/
theorem isSEquivalent_iff_forall {m : ℕ} (V : Matrix (Fin n) (Fin n) ℤ)
    (W : Matrix (Fin m) (Fin m) ℤ) :
    V.IsSEquivalent W ↔
      ∀ R : (Σ k, Matrix (Fin k) (Fin k) ℤ) → (Σ k, Matrix (Fin k) (Fin k) ℤ) → Prop,
        Equivalence R →
        (∀ (k : ℕ) (U P : Matrix (Fin k) (Fin k) ℤ), IsUnit P.det →
          R ⟨k, U⟩ ⟨k, P.transpose * U * P⟩) →
        (∀ (k : ℕ) (U : Matrix (Fin k) (Fin k) ℤ) (ξ : Fin k → ℤ),
          R ⟨k, U⟩ ⟨k + 2, columnEnlargement U ξ⟩ ∧ R ⟨k, U⟩ ⟨k + 2, rowEnlargement U ξ⟩) →
        R ⟨n, V⟩ ⟨m, W⟩ := by
  constructor
  · intro h R hR hc he
    have key : ∀ a b, Relation.EqvGen IsSEquivalent.Move a b → R a b := by
      intro a b hab
      induction hab with
      | rel a b h =>
        rcases (move_iff a b).1 h with ⟨P, hP, rfl⟩ | ⟨ξ, rfl⟩ | ⟨ξ, rfl⟩
        · exact hc _ a.2 P hP
        · exact (he _ a.2 ξ).1
        · exact (he _ a.2 ξ).2
      | refl a => exact hR.refl a
      | symm _ _ _ ih => exact hR.symm ih
      | trans _ _ _ _ _ ih ih' => exact hR.trans ih ih'
    exact key _ _ h
  · intro h
    exact h (Relation.EqvGen IsSEquivalent.Move) (Relation.EqvGen.is_equivalence _)
      (fun k U P hP => .rel _ _ (.congr U P hP)) fun k U ξ => isSEquivalent_enlargement U ξ

/-- The determinant of a matrix bordered by a column, a row and the block `(0, p; q, 0)`, for a
unit `q`: the border can be cleared. -/
theorem det_bordered {R : Type*} [CommRing R] (S : Matrix (Fin n) (Fin n) R) (a b : Fin n → R)
    (p q u : R) (h : u * q = 1) :
    (fromBlocks S (of fun i j => ![a i, 0] j) (of fun i j => ![b j, 0] i)
      !![0, p; q, 0]).det = -(p * q) * S.det := by
  have hA : (of fun i j => ![a i, 0] j : Matrix (Fin n) (Fin 2) R) =
      (of fun i j => ![0, u * a i] j) * !![0, p; q, 0] := by
    refine Matrix.ext fun i j => ?_
    rw [mul_apply, Fin.sum_univ_two]
    fin_cases j
    · simp only [of_apply, Fin.zero_eta, Fin.isValue, cons_val_zero, cons_val_one, cons_val',
        cons_val_fin_one, mul_zero, zero_add]
      linear_combination (-a i) * h
    · simp
  have hB : (of fun i j => ![0, u * a i] j : Matrix (Fin n) (Fin 2) R) *
      (of fun i j => ![b j, 0] i : Matrix (Fin 2) (Fin n) R) = 0 := by
    refine Matrix.ext fun i j => ?_
    rw [mul_apply, Fin.sum_univ_two]
    simp
  have e : fromBlocks S (of fun i j => ![a i, 0] j) (of fun i j => ![b j, 0] i) !![0, p; q, 0] =
      fromBlocks 1 (of fun i j => ![0, u * a i] j) 0 (1 : Matrix (Fin 2) (Fin 2) R) *
        fromBlocks S 0 (of fun i j => ![b j, 0] i) !![0, p; q, 0] := by
    rw [fromBlocks_multiply, hB, ← hA]
    simp
  rw [e, det_mul, det_fromBlocks_zero₂₁, det_fromBlocks_zero₁₂]
  simp [det_fin_two, mul_comm]

/-- Property. In every commutative ring with a unit `t`, both enlargements multiply the
determinant of `V - t Vᵀ` by `t`. -/
theorem det_enlargement_sub {R : Type*} [CommRing R] (f : ℤ →+* R) (t u : R) (h : u * t = 1)
    (V : Matrix (Fin n) (Fin n) ℤ) (ξ : Fin n → ℤ) :
    ((columnEnlargement V ξ).map f - t • (columnEnlargement V ξ).transpose.map f).det =
        t * (V.map f - t • V.transpose.map f).det ∧
      ((rowEnlargement V ξ).map f - t • (rowEnlargement V ξ).transpose.map f).det =
        t * (V.map f - t • V.transpose.map f).det := by
  have h₁ : (columnEnlargement V ξ).map f - t • (columnEnlargement V ξ).transpose.map f =
      (fromBlocks (V.map f - t • V.transpose.map f)
        (of fun i j => ![f (ξ i), 0] j) (of fun i j => ![-t * f (ξ j), 0] i)
        !![0, 1; -t, 0]).submatrix finSumFinEquiv.symm finSumFinEquiv.symm := by
    rw [columnEnlargement, reindex_apply]
    refine Matrix.ext fun i j => ?_
    simp only [Matrix.sub_apply, Matrix.smul_apply, map_apply, transpose_apply, submatrix_apply]
    generalize finSumFinEquiv.symm i = i'
    generalize finSumFinEquiv.symm j = j'
    rcases i' with i' | i' <;> rcases j' with j' | j'
    · simp
    · fin_cases j' <;> simp
    · fin_cases i' <;> simp
    · fin_cases i' <;> fin_cases j' <;> simp
  have h₂ : (rowEnlargement V ξ).map f - t • (rowEnlargement V ξ).transpose.map f =
      (fromBlocks (V.map f - t • V.transpose.map f)
        (of fun i j => ![-t * f (ξ i), 0] j) (of fun i j => ![f (ξ j), 0] i)
        !![0, -t; 1, 0]).submatrix finSumFinEquiv.symm finSumFinEquiv.symm := by
    rw [rowEnlargement, columnEnlargement, reindex_apply]
    refine Matrix.ext fun i j => ?_
    simp only [Matrix.sub_apply, Matrix.smul_apply, map_apply, transpose_apply, submatrix_apply]
    generalize finSumFinEquiv.symm i = i'
    generalize finSumFinEquiv.symm j = j'
    rcases i' with i' | i' <;> rcases j' with j' | j'
    · simp
    · fin_cases j' <;> simp
    · fin_cases i' <;> simp
    · fin_cases i' <;> fin_cases j' <;> simp
  rw [h₁, h₂, det_submatrix_equiv_self, det_submatrix_equiv_self,
    det_bordered _ _ _ 1 (-t) (-u) (by rw [neg_mul_neg, h]),
    det_bordered _ _ _ (-t) 1 1 (one_mul 1)]
  exact ⟨by ring, by ring⟩

/-- Property. An enlargement multiplies the Alexander polynomial `det (V - t Vᵀ)` by the unit `t`.
-/
theorem seifertAlexander_enlargement (V : Matrix (Fin n) (Fin n) ℤ) (ξ : Fin n → ℤ) :
    (columnEnlargement V ξ).seifertAlexander = T 1 * V.seifertAlexander ∧
      (rowEnlargement V ξ).seifertAlexander = T 1 * V.seifertAlexander :=
  det_enlargement_sub C (T 1) (T (-1)) (by rw [← T_add]; simp) V ξ

/-- Property. An enlargement keeps the determinant of `V - Vᵀ`, which is `1` for a knot. -/
theorem det_sub_transpose_enlargement (V : Matrix (Fin n) (Fin n) ℤ) (ξ : Fin n → ℤ) :
    (columnEnlargement V ξ - (columnEnlargement V ξ).transpose).det = (V - V.transpose).det ∧
      (rowEnlargement V ξ - (rowEnlargement V ξ).transpose).det = (V - V.transpose).det := by
  simpa using det_enlargement_sub (RingHom.id ℤ) 1 1 (one_mul 1) V ξ

/-- Non-example. An enlargement is singular, so an invertible matrix is not an enlargement. -/
theorem det_enlargement (V : Matrix (Fin n) (Fin n) ℤ) (ξ : Fin n → ℤ) :
    (columnEnlargement V ξ).det = 0 ∧ (rowEnlargement V ξ).det = 0 := by
  obtain ⟨-, -, -, h4, -, -, h7, h8⟩ := columnEnlargement_apply V ξ
  obtain ⟨-, -, -, h4', -, -, h7', h8'⟩ := rowEnlargement_apply V ξ
  constructor
  · refine det_eq_zero_of_row_eq_zero (Fin.natAdd n 1) fun j => ?_
    refine Fin.addCases (fun j => h4 1 j) (fun j => ?_) j
    fin_cases j
    exacts [h7, h8]
  · refine det_eq_zero_of_column_eq_zero (Fin.natAdd n 1) fun i => ?_
    refine Fin.addCases (fun i => h4' i 1) (fun i => ?_) i
    fin_cases i
    exacts [h7', h8']

end Published3
