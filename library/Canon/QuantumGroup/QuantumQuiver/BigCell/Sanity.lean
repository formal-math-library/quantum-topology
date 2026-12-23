/-
Tests for the big cell of the general linear group.
-/
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.ReflectionAlgebra
import Canon.QuantumGroup.QuantumQuiver.BigCell
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# Tests for the big cell

The members are the matrices all of whose lower right corner minors are units; a matrix with zero upper left entry can be a member, one with zero lower
right entry cannot; invertible scalar matrices are members and the big cell is not everything;
under the reflection equation the lower right entry is the `q`-central one.
-/

noncomputable section

namespace QuantumGroup.BigCellSanity

open Matrix

variable {R : Type*} [CommRing R] {N : ℕ}

/-- Every lower right corner minor of a matrix in the big cell is a unit. -/
theorem isUnit_corner {M : Matrix (Fin N) (Fin N) R} (h : M ∈ bigCell R N) (p : ℕ) :
    IsUnit (M.submatrix (Subtype.val : {i : Fin N // p ≤ (i : ℕ)} → Fin N) Subtype.val).det := by
  obtain ⟨U, L, hU, hL, hUd, hLd, rfl⟩ := h
  let e : {i : Fin N // p ≤ (i : ℕ)} → Fin N := Subtype.val
  have hmul : (U * L).submatrix e e = U.submatrix e e * L.submatrix e e := by
    ext i j
    simp only [submatrix_apply, mul_apply, e]
    rw [← Finset.sum_subtype (Finset.univ.filter fun k : Fin N => p ≤ (k : ℕ))
      (by simp) fun k => U i.1 k * L k j.1]
    refine (Finset.sum_filter_of_ne fun k _ hk => ?_).symm
    by_contra hp
    have hlt : k < i.1 := by
      have h1 := not_le.1 hp
      have h2 := i.2
      exact Fin.lt_def.2 (by omega)
    exact hk (by rw [hU hlt, zero_mul])
  have hU' : (U.submatrix e e).BlockTriangular id := fun i j hij => hU hij
  have hL' : (L.submatrix e e).BlockTriangular OrderDual.toDual := fun i j hij => hL hij
  have hdiag : ∀ {X : Matrix (Fin N) (Fin N) R}, IsUnit (∏ i, X i i) → ∀ i, IsUnit (X i i) :=
    fun hX i => (IsUnit.prod_iff.1 hX) i (Finset.mem_univ i)
  rw [det_of_isUpperTriangular hU] at hUd
  rw [det_of_isLowerTriangular L hL] at hLd
  rw [hmul, det_mul, det_of_isUpperTriangular hU', det_of_isLowerTriangular _ hL']
  exact (IsUnit.prod_iff.2 fun i _ => hdiag hUd i.1).mul
    (IsUnit.prod_iff.2 fun i _ => hdiag hLd i.1)

/-- A matrix all of whose lower right corner minors are units lies in the big cell: with the
preceding test, the corner minors decide membership, over every commutative ring. -/
theorem mem_of_isUnit_corner {N : ℕ} (M : Matrix (Fin N) (Fin N) R)
    (h : ∀ p : ℕ, IsUnit (M.submatrix
      (Subtype.val : {i : Fin N // p ≤ (i : ℕ)} → Fin N) Subtype.val).det) :
    M ∈ bigCell R N := by
  induction N with
  | zero => exact ⟨1, 1, blockTriangular_one, blockTriangular_one, by simp, by simp,
      Subsingleton.elim _ _⟩
  | succ N ih =>
    obtain ⟨U, L, hU, hL, hUd, hLd, hM⟩ := ih (M.submatrix Fin.succ Fin.succ) fun p => by
      let e : {i : Fin N // p ≤ (i : ℕ)} ≃ {i : Fin (N + 1) // p + 1 ≤ (i : ℕ)} :=
        { toFun i := ⟨i.1.succ, Nat.succ_le_succ i.2⟩
          invFun i := ⟨i.1.pred fun h => by simpa [h] using i.2, by
            have := i.2; simp; omega⟩
          left_inv i := by simp
          right_inv i := by simp }
      have := h (p + 1)
      rw [← det_submatrix_equiv_self e] at this
      exact this
    obtain ⟨U₁, hU₁⟩ := (isUnit_iff_isUnit_det U).2 hUd
    obtain ⟨L₁, hL₁⟩ := (isUnit_iff_isUnit_det L).2 hLd
    let v := (fun j => M 0 j.succ) ᵥ* (↑L₁⁻¹ : Matrix (Fin N) (Fin N) R)
    let w := (↑U₁⁻¹ : Matrix (Fin N) (Fin N) R) *ᵥ fun i => M i.succ 0
    let U' : Matrix (Fin (N + 1)) (Fin (N + 1)) R :=
      of (Fin.cons (Fin.cons (M 0 0 - v ⬝ᵥ w) v) fun i => Fin.cons 0 (U i))
    let L' : Matrix (Fin (N + 1)) (Fin (N + 1)) R :=
      of (Fin.cons (Fin.cons 1 0) fun i => Fin.cons (w i) (L i))
    have hv : v ᵥ* L = fun j => M 0 j.succ := by
      simp only [v, vecMul_vecMul, ← hL₁, Units.inv_mul, vecMul_one]
    have hw : U *ᵥ w = fun i => M i.succ 0 := by
      simp only [w, mulVec_mulVec, ← hU₁, Units.mul_inv, one_mulVec]
    have hU' : U'.BlockTriangular id := by
      intro i j hij
      induction i using Fin.cases with
      | zero => exact absurd hij (Fin.not_lt_zero _)
      | succ i =>
        induction j using Fin.cases with
        | zero => rfl
        | succ j => exact hU (Fin.succ_lt_succ_iff.1 hij)
    have hL' : L'.BlockTriangular OrderDual.toDual := by
      intro i j hij
      induction j using Fin.cases with
      | zero => exact absurd (show i < 0 from hij) (Fin.not_lt_zero _)
      | succ j =>
        induction i using Fin.cases with
        | zero => rfl
        | succ i => exact hL (show i < j from Fin.succ_lt_succ_iff.1 hij)
    have hM' : M = U' * L' := by
      ext i j
      rw [mul_apply, Fin.sum_univ_succ]
      induction i using Fin.cases with
      | zero =>
        induction j using Fin.cases with
        | zero => simp [U', L', dotProduct]
        | succ j => simpa [U', L', vecMul, dotProduct] using (congrFun hv j).symm
      | succ i =>
        induction j using Fin.cases with
        | zero => simpa [U', L', mulVec, dotProduct] using (congrFun hw i).symm
        | succ j => simpa [U', L', mul_apply] using congrFun (congrFun hM i) j
    have hd := h 0
    rw [← det_submatrix_equiv_self (Equiv.subtypeUnivEquiv fun i : Fin (N + 1) => Nat.zero_le i).symm]
      at hd
    have hd' : IsUnit (U'.det * L'.det) := by
      rw [← det_mul, ← hM']
      exact hd
    exact ⟨U', L', hU', hL', isUnit_of_mul_isUnit_left hd', isUnit_of_mul_isUnit_right hd', hM'⟩

/-- For two by two matrices the two lower right minors decide membership. -/
theorem mem_two_iff {K : Type*} [Field K] (M : Matrix (Fin 2) (Fin 2) K) :
    M ∈ bigCell K 2 ↔ M 1 1 ≠ 0 ∧ M.det ≠ 0 := by
  constructor
  · intro h
    obtain ⟨U, L, hU, hL, hUd, hLd, rfl⟩ := h
    have a : U 1 0 = 0 := hU (by decide)
    have b : L 0 1 = 0 := hL (by decide)
    have hU2 : U 0 0 * U 1 1 ≠ 0 := by
      simpa [det_fin_two, a] using hUd.ne_zero
    have hL2 : L 0 0 * L 1 1 ≠ 0 := by
      simpa [det_fin_two, b] using hLd.ne_zero
    refine ⟨?_, by rw [det_mul]; exact mul_ne_zero hUd.ne_zero hLd.ne_zero⟩
    simpa [mul_apply, a] using mul_ne_zero (right_ne_zero_of_mul hU2) (right_ne_zero_of_mul hL2)
  · rintro ⟨h, hd⟩
    have hd' : M 0 0 - M 0 1 * M 1 0 / M 1 1 ≠ 0 := by
      rw [det_fin_two] at hd
      intro e
      apply hd
      field_simp at e
      simpa using e
    refine ⟨!![M 0 0 - M 0 1 * M 1 0 / M 1 1, M 0 1; 0, M 1 1], !![1, 0; M 1 0 / M 1 1, 1],
      ?_, ?_, ?_, by simp [det_fin_two], ?_⟩
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all
    · intro i j hij
      replace hij : i < j := hij
      fin_cases i <;> fin_cases j <;> simp_all
    · simp [det_fin_two, hd', h]
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [mul_apply] <;> field_simp <;> ring

/-- A zero upper left entry is allowed, a zero lower right entry is not. -/
theorem corner_example :
    (!![0, 1; 1, 1] : Matrix (Fin 2) (Fin 2) ℂ) ∈ bigCell ℂ 2 ∧
      (!![1, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ) ∉ bigCell ℂ 2 := by
  simp [mem_two_iff, det_fin_two]

/-- The invertible scalar matrices lie in the big cell, so the centre of `GL_N` does. -/
theorem scalar_mem (c : Rˣ) : (c : R) • (1 : Matrix (Fin N) (Fin N) R) ∈ bigCell R N := by
  refine ⟨(c : R) • 1, 1, fun i j hij => ?_, blockTriangular_one, ?_, by simp, by simp⟩
  · simp [one_apply, (show i ≠ j from ne_of_gt hij)]
  · rw [det_smul, det_one, mul_one]
    exact c.isUnit.pow _

/-- The members are invertible. -/
theorem isUnit_det {M : Matrix (Fin N) (Fin N) R} (h : M ∈ bigCell R N) : IsUnit M.det := by
  obtain ⟨U, L, -, -, hUd, hLd, rfl⟩ := h
  rw [det_mul]
  exact hUd.mul hLd

/-- In a solution of the reflection equation of this R-matrix the lower right entry commutes
with the upper left one and `q ^ 2`-commutes with the others: the corner of the big cell is the
`q`-central one. -/
theorem reflection_corner (q : ℂˣ) {B : Type*} [Ring B] [Algebra ℂ B]
    {A : Matrix (Fin 2) (Fin 2) B} (h : QuiverFrobenius.IsReflection q A) :
    A 1 1 * A 0 0 = A 0 0 * A 1 1 ∧ A 1 1 * A 0 1 = (q : ℂ) ^ 2 • (A 0 1 * A 1 1) ∧
      A 1 0 * A 1 1 = (q : ℂ) ^ 2 • (A 1 1 * A 1 0) := by
  have q0 : (q : ℂ) ≠ 0 := q.ne_zero
  have ed := congrFun (congrFun h (0, 1)) (0, 1)
  have eg := congrFun (congrFun h (0, 1)) (1, 1)
  have eh := congrFun (congrFun h (1, 1)) (0, 1)
  simp [QuiverFrobenius.rMat, QuiverFrobenius.rMat21, glRMatrix, Matrix.mul_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two, Algebra.algebraMap_eq_smul_one, add_mul,
      smul_add] at ed eg eh
  refine ⟨?_, ?_, ?_⟩
  · linear_combination (norm := module) -ed
  · linear_combination (norm := (match_scalars <;> field_simp <;> ring)) -(q : ℂ) • eg
  · linear_combination (norm := (match_scalars <;> field_simp <;> ring)) (q : ℂ) • eh

end QuantumGroup.BigCellSanity

end
