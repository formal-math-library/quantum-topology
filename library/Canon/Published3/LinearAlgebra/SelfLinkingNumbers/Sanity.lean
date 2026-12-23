/-
Tests of `Published3.selfLinkingNumbers`.
-/
import Canon.Published3.LinearAlgebra.SelfLinkingNumbers
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Tests of the self-linking numbers of an integer matrix

The formula `xᵀ A⁻¹ x` for invertible matrices; the number depends only on the class of `x` in the
cokernel; unimodular matrices and the zero matrix have the number zero only; the matrices `(5)` and
`(3)`, linking matrices of surgeries that give lens spaces; a change of basis, and the sum with a
unimodular matrix, change nothing.
-/

namespace Published3.SelfLinkingNumbersSanity

open scoped Matrix

variable {ι : Type*} [Fintype ι]

/-- For an invertible matrix the self-linking numbers are the classes of `xᵀ A⁻¹ x`, for all
integral vectors `x`. -/
theorem selfLinkingNumbers_eq_range [DecidableEq ι] (A : Matrix ι ι ℤ) (hA : A.det ≠ 0) :
    selfLinkingNumbers A = Set.range fun x : ι → ℤ =>
      (((fun i => (x i : ℚ)) ⬝ᵥ (A.map (Int.cast : ℤ → ℚ))⁻¹ *ᵥ fun i => (x i : ℚ) : ℚ) :
        AddCircle (1 : ℚ)) := by
  have hdet : (A.map (Int.cast : ℤ → ℚ)).det ≠ 0 := by
    rw [show A.map (Int.cast : ℤ → ℚ) = (Int.castRingHom ℚ).mapMatrix A from rfl,
      ← RingHom.map_det]
    simpa using hA
  have hu : IsUnit (A.map (Int.cast : ℤ → ℚ)).det := isUnit_iff_ne_zero.2 hdet
  ext q
  constructor
  · rintro ⟨x, y, h, rfl⟩
    refine ⟨x, ?_⟩
    dsimp only
    rw [← h, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hu, Matrix.one_mulVec, dotProduct_comm]
  · rintro ⟨x, rfl⟩
    refine ⟨x, (A.map (Int.cast : ℤ → ℚ))⁻¹ *ᵥ fun i => (x i : ℚ), ?_, ?_⟩
    · rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec]
    · rw [dotProduct_comm]

/-- Two rational numbers have the same class in `ℚ/ℤ` when they differ by an integer. -/
theorem coe_eq_coe_iff {a b : ℚ} :
    (a : AddCircle (1 : ℚ)) = (b : AddCircle (1 : ℚ)) ↔ ∃ n : ℤ, a = b + n := by
  rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
  exact exists_congr fun n => by
    rw [zsmul_one, eq_sub_iff_add_eq', eq_comm]

/-- An integer matrix applied to an integral vector, read in the rational numbers. -/
theorem map_mulVec_intCast (A : Matrix ι ι ℤ) (z : ι → ℤ) :
    A.map (Int.cast : ℤ → ℚ) *ᵥ (fun i => (z i : ℚ)) = fun i => ((A *ᵥ z) i : ℚ) := by
  ext i
  simp [Matrix.mulVec, dotProduct]

/-- The product of two integer matrices, read in the rational numbers. -/
theorem map_mul_intCast (A B : Matrix ι ι ℤ) :
    (A * B).map (Int.cast : ℤ → ℚ) = A.map Int.cast * B.map Int.cast :=
  Matrix.map_mul (f := Int.castRingHom ℚ)

/-- The number depends only on the class of `x` in the cokernel of the symmetric matrix `A`: it
does not change when an element `A z` of the image is added to `x`, and `z` to its preimage `y`. -/
theorem coe_dotProduct_add (A : Matrix ι ι ℤ) (hA : A.IsSymm) (x z : ι → ℤ) (y : ι → ℚ)
    (h : A.map (Int.cast : ℤ → ℚ) *ᵥ y = fun i => (x i : ℚ)) :
    (((y + fun i => (z i : ℚ)) ⬝ᵥ (fun i => ((x + A *ᵥ z) i : ℚ)) : ℚ) : AddCircle (1 : ℚ)) =
      ((y ⬝ᵥ fun i => (x i : ℚ) : ℚ) : AddCircle (1 : ℚ)) := by
  have h₁ : (y ⬝ᵥ fun i => ((A *ᵥ z) i : ℚ)) = (fun i => (x i : ℚ)) ⬝ᵥ fun i => (z i : ℚ) := by
    rw [← map_mulVec_intCast, ← h, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      ← Matrix.transpose_map, hA]
  have h₂ : (fun i => ((x + A *ᵥ z) i : ℚ)) =
      (fun i => (x i : ℚ)) + fun i => ((A *ᵥ z) i : ℚ) := by
    ext i
    simp
  refine coe_eq_coe_iff.2 ⟨2 * (x ⬝ᵥ z) + z ⬝ᵥ A *ᵥ z, ?_⟩
  rw [h₂, add_dotProduct, dotProduct_add, dotProduct_add, h₁]
  simp only [dotProduct, Int.cast_add, Int.cast_mul, Int.cast_sum, Int.cast_ofNat]
  rw [Finset.sum_congr rfl fun i _ => mul_comm (z i : ℚ) (x i : ℚ)]
  ring

/-- A unimodular matrix, such as the linking matrix of a link that presents a homology sphere, has
no self-linking number but zero. -/
theorem selfLinkingNumbers_of_isUnit_det [DecidableEq ι] (A : Matrix ι ι ℤ) (hA : IsUnit A.det) :
    selfLinkingNumbers A = {0} := by
  refine Set.eq_singleton_iff_unique_mem.2 ⟨⟨0, 0, by ext i; simp, by simp⟩, ?_⟩
  rintro _ ⟨x, y, h, rfl⟩
  have hy : y = fun i => ((A⁻¹ *ᵥ x) i : ℚ) := by
    rw [← map_mulVec_intCast, ← h, Matrix.mulVec_mulVec]
    rw [← map_mul_intCast, Matrix.nonsing_inv_mul A hA, Matrix.map_one _ Int.cast_zero Int.cast_one,
      Matrix.one_mulVec]
  rw [hy, ← AddCircle.coe_zero, coe_eq_coe_iff]
  exact ⟨A⁻¹ *ᵥ x ⬝ᵥ x, by simp [dotProduct]⟩

/-- So has the zero matrix, whose cokernel has no torsion. -/
theorem selfLinkingNumbers_zero : selfLinkingNumbers (0 : Matrix ι ι ℤ) = {0} := by
  refine Set.eq_singleton_iff_unique_mem.2 ⟨⟨0, 0, by ext i; simp, by simp⟩, ?_⟩
  rintro _ ⟨x, y, h, rfl⟩
  rw [← h]
  simp

/-- The matrix `(p)`, for surgery on the unknot with framing `p`, which gives a lens space: the
self-linking numbers are the classes of `k² / p`. -/
theorem mem_selfLinkingNumbers_unknot {p : ℤ} (hp : p ≠ 0) (q : AddCircle (1 : ℚ)) :
    q ∈ selfLinkingNumbers !![p] ↔ ∃ k : ℤ, q = ((k ^ 2 / p : ℚ) : AddCircle (1 : ℚ)) := by
  have hp' : (p : ℚ) ≠ 0 := Int.cast_ne_zero.2 hp
  constructor
  · rintro ⟨x, y, h, rfl⟩
    have h₀ : (p : ℚ) * y 0 = x 0 := by simpa [Matrix.mulVec, dotProduct] using congrFun h 0
    refine ⟨x 0, congrArg _ ?_⟩
    simp only [dotProduct, Fin.sum_univ_one, ← h₀]
    field_simp
  · rintro ⟨k, rfl⟩
    refine ⟨fun _ => k, fun _ => k / p, ?_, congrArg _ ?_⟩
    · ext i
      simp [Matrix.mulVec, dotProduct, Subsingleton.elim i 0, mul_div_cancel₀ _ hp']
    · simp [dotProduct, sq, div_mul_eq_mul_div]

/-- For `p = 5` the number `1/5` occurs, while `2/5` does not. -/
theorem selfLinkingNumbers_five :
    ((1 / 5 : ℚ) : AddCircle (1 : ℚ)) ∈ selfLinkingNumbers !![5] ∧
      ((2 / 5 : ℚ) : AddCircle (1 : ℚ)) ∉ selfLinkingNumbers !![5] := by
  simp only [mem_selfLinkingNumbers_unknot (p := 5) (by decide), coe_eq_coe_iff]
  refine ⟨⟨1, 0, by norm_num⟩, ?_⟩
  rintro ⟨k, n, h⟩
  have h' : (2 : ℤ) = k ^ 2 + 5 * n := by
    have : (2 : ℚ) = k ^ 2 + 5 * n := by linear_combination 5 * h
    exact_mod_cast this
  have h₅ := congrArg (Int.cast : ℤ → ZMod 5) h'
  push_cast at h₅
  rw [show (5 : ZMod 5) = 0 from rfl, zero_mul, add_zero] at h₅
  exact absurd h₅ (by generalize (k : ZMod 5) = a; revert a; decide)

/-- The signs count: `1/3` occurs for `(3)` and not for `(-3)`. -/
theorem selfLinkingNumbers_three :
    ((1 / 3 : ℚ) : AddCircle (1 : ℚ)) ∈ selfLinkingNumbers !![3] ∧
      ((1 / 3 : ℚ) : AddCircle (1 : ℚ)) ∉ selfLinkingNumbers !![-3] := by
  simp only [mem_selfLinkingNumbers_unknot (p := 3) (by decide),
    mem_selfLinkingNumbers_unknot (p := -3) (by decide), coe_eq_coe_iff]
  refine ⟨⟨1, 0, by norm_num⟩, ?_⟩
  rintro ⟨k, n, h⟩
  have h' : (1 : ℤ) = -k ^ 2 + 3 * n := by
    have : (1 : ℚ) = -k ^ 2 + 3 * n := by
      push_cast at h
      linear_combination 3 * h
    exact_mod_cast this
  have h₃ := congrArg (Int.cast : ℤ → ZMod 3) h'
  push_cast at h₃
  rw [show (3 : ZMod 3) = 0 from rfl, zero_mul, add_zero] at h₃
  exact absurd h₃ (by generalize (k : ZMod 3) = a; revert a; decide)

/-- One half of the invariance under changes of the basis. -/
theorem selfLinkingNumbers_subset [DecidableEq ι] (A P : Matrix ι ι ℤ) (hP : IsUnit P.det) :
    selfLinkingNumbers (Pᵀ * A * P) ⊆ selfLinkingNumbers A := by
  rintro _ ⟨x, y, h, rfl⟩
  have hP' : IsUnit Pᵀ.det := by rwa [Matrix.det_transpose]
  refine ⟨Pᵀ⁻¹ *ᵥ x, P.map Int.cast *ᵥ y, ?_, congrArg _ ?_⟩
  · rw [← map_mulVec_intCast, ← h, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← map_mul_intCast,
      ← map_mul_intCast, Matrix.mul_assoc Pᵀ, Matrix.nonsing_inv_mul_cancel_left _ _ hP']
  · rw [← map_mulVec_intCast, Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec,
      ← Matrix.transpose_map, ← map_mul_intCast, Matrix.mul_nonsing_inv _ hP',
      Matrix.map_one _ Int.cast_zero Int.cast_one, Matrix.vecMul_one]

/-- A change of the basis of `ℤⁿ` does not change the self-linking numbers. -/
theorem selfLinkingNumbers_congr [DecidableEq ι] (A P : Matrix ι ι ℤ) (hP : IsUnit P.det) :
    selfLinkingNumbers (Pᵀ * A * P) = selfLinkingNumbers A := by
  refine (selfLinkingNumbers_subset A P hP).antisymm ?_
  have h := selfLinkingNumbers_subset (Pᵀ * A * P) P⁻¹ (Matrix.isUnit_nonsing_inv_det P hP)
  have e : P⁻¹ᵀ * (Pᵀ * A * P) * P⁻¹ = A := by
    rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv_cancel_right _ _ hP, ← Matrix.mul_assoc,
      ← Matrix.transpose_mul, Matrix.mul_nonsing_inv P hP, Matrix.transpose_one, Matrix.one_mul]
  rwa [e] at h

/-- The sum with a unimodular matrix, such as the matrix `(±1)` of a blow-up, does not change the
self-linking numbers. -/
theorem selfLinkingNumbers_fromBlocks {κ : Type*} [Fintype κ] [DecidableEq κ] (A : Matrix ι ι ℤ)
    (U : Matrix κ κ ℤ) (hU : IsUnit U.det) :
    selfLinkingNumbers (Matrix.fromBlocks A 0 0 U) = selfLinkingNumbers A := by
  have key (x : ι ⊕ κ → ℤ) (y : ι ⊕ κ → ℚ) :
      (Matrix.fromBlocks A 0 0 U).map (Int.cast : ℤ → ℚ) *ᵥ y = (fun i => (x i : ℚ)) ↔
        A.map (Int.cast : ℤ → ℚ) *ᵥ (y ∘ Sum.inl) = (fun i => (x (Sum.inl i) : ℚ)) ∧
        U.map (Int.cast : ℤ → ℚ) *ᵥ (y ∘ Sum.inr) = fun i => (x (Sum.inr i) : ℚ) := by
    rw [Matrix.fromBlocks_map, Matrix.fromBlocks_mulVec, funext_iff, funext_iff, funext_iff,
      Sum.forall]
    simp
  ext q
  constructor
  · rintro ⟨x, y, h, rfl⟩
    obtain ⟨h₁, h₂⟩ := (key x y).1 h
    refine ⟨x ∘ Sum.inl, y ∘ Sum.inl, h₁, ?_⟩
    have h₃ : ((y ∘ Sum.inr ⬝ᵥ fun i => (x (Sum.inr i) : ℚ) : ℚ) : AddCircle (1 : ℚ)) ∈
        selfLinkingNumbers U := ⟨x ∘ Sum.inr, y ∘ Sum.inr, h₂, rfl⟩
    rw [selfLinkingNumbers_of_isUnit_det U hU] at h₃
    rw [dotProduct, Fintype.sum_sum_type, AddCircle.coe_add]
    exact (congrArg _ h₃).trans (add_zero _)
  · rintro ⟨x, y, h, rfl⟩
    refine ⟨Sum.elim x 0, Sum.elim y 0, (key _ _).2 ⟨by simpa using h, by ext i; simp⟩, ?_⟩
    simp [dotProduct]

end Published3.SelfLinkingNumbersSanity
