/-
Tests for dual codes and check matrices of mutually dual codes.
-/
import Canon.Published.Coding.DualCode
import Mathlib

/-!
# Tests for dual codes

* The dual of the dual is the code, and the dimensions add up to the length.
* The dual of the code with the check matrix `H` is the row space of `H`.
* The standard form: `(A | 1)` and `(1 | -Aᵀ)` are check matrices of mutually dual codes; this
  gives the Hamming and the simplex code of length `7`, and a self-dual code of length `2`.
* The repetition code and the code of the words of sum zero are dual to each other.
* Two matrices with orthogonal rows that are too few are not such a pair.
-/

namespace Published.Coding

namespace DualCodeSanity

open Matrix Module

variable {F ι m k : Type*} [Field F] [Fintype ι]

/-- A word is in the dual code when it is orthogonal to all words of the code. -/
theorem mem_dualCode_iff {C : Submodule F (ι → F)} {v : ι → F} :
    v ∈ dualCode C ↔ ∀ u ∈ C, ∑ i, u i * v i = 0 :=
  Iff.rfl

/-- The dot product is symmetric. -/
theorem isRefl_dotProductBilin :
    LinearMap.BilinForm.IsRefl (dotProductBilin F F : LinearMap.BilinForm F (ι → F)) :=
  fun u v h => (dotProduct_comm v u).trans h

/-- The dot product is nondegenerate. -/
theorem nondegenerate_dotProductBilin :
    (dotProductBilin F F : LinearMap.BilinForm F (ι → F)).Nondegenerate := by
  classical
  refine ⟨fun u h => dotProduct_eq_zero u h, fun u h => dotProduct_eq_zero u fun v => ?_⟩
  rw [dotProduct_comm]
  exact h v

/-- Property. The dual of the dual code is the code. -/
theorem dualCode_dualCode (C : Submodule F (ι → F)) : dualCode (dualCode C) = C :=
  LinearMap.BilinForm.orthogonal_orthogonal nondegenerate_dotProductBilin isRefl_dotProductBilin C

/-- Property. The dimensions of a code and its dual add up to the length. -/
theorem finrank_add_finrank_dualCode (C : Submodule F (ι → F)) :
    finrank F C + finrank F (dualCode C) = Fintype.card ι := by
  have h := LinearMap.BilinForm.finrank_orthogonal nondegenerate_dotProductBilin C
  have h' := C.finrank_le
  rw [finrank_pi] at h h'
  rw [dualCode]
  change finrank F C + finrank F (LinearMap.BilinForm.orthogonal (dotProductBilin F F) C) = _
  omega

/-- The dual of the row space of a matrix is the code with this check matrix. -/
theorem dualCode_span_row (H : Matrix m ι F) :
    dualCode (Submodule.span F (Set.range H.row)) = LinearMap.ker H.mulVecLin := by
  ext v
  rw [mem_dualCode_iff, LinearMap.mem_ker, funext_iff]
  refine ⟨fun h i => h _ (Submodule.subset_span ⟨i, rfl⟩), fun h u hu => ?_⟩
  induction hu using Submodule.span_induction with
  | mem u hu => obtain ⟨i, rfl⟩ := hu; exact h i
  | zero => simp
  | add u w _ _ hu hw => simp [add_mul, Finset.sum_add_distrib, hu, hw]
  | smul c u _ hu => simp [mul_assoc, ← Finset.mul_sum, hu]

/-- Property. The dual of the code with the check matrix `H` is the row space of `H`. -/
theorem dualCode_ker (H : Matrix m ι F) :
    dualCode (LinearMap.ker H.mulVecLin) = Submodule.span F (Set.range H.row) := by
  rw [← dualCode_span_row, dualCode_dualCode]

/-- Property. The relation is symmetric. -/
theorem IsDualCheckPair.symm {H : Matrix m ι F} {K : Matrix k ι F} (h : IsDualCheckPair H K) :
    IsDualCheckPair K H := by
  rw [IsDualCheckPair, h, dualCode_dualCode]

/-- Property. Two matrices are check matrices of mutually dual codes when their rows are orthogonal
and the code of each is spanned by the rows of the other. -/
theorem isDualCheckPair_iff (H : Matrix m ι F) (K : Matrix k ι F) :
    IsDualCheckPair H K ↔ H * Kᵀ = 0 ∧
      LinearMap.ker H.mulVecLin = Submodule.span F (Set.range K.row) ∧
      LinearMap.ker K.mulVecLin = Submodule.span F (Set.range H.row) := by
  refine ⟨fun h => ⟨?_, ?_, ?_⟩, fun h => ?_⟩
  · ext i j
    have hj : K.row j ∈ LinearMap.ker H.mulVecLin := by
      rw [← dualCode_dualCode (LinearMap.ker H.mulVecLin), ← h, dualCode_ker]
      exact Submodule.subset_span ⟨j, rfl⟩
    exact congrFun hj i
  · rw [← dualCode_ker, h, dualCode_dualCode]
  · rw [← dualCode_ker, h]
  · rw [IsDualCheckPair, h.2.2, dualCode_ker]

/-- Example. The standard form: for every matrix `A`, the matrices `(A | 1)` and `(1 | -Aᵀ)` are
check matrices of mutually dual codes. -/
theorem isDualCheckPair_standard [Fintype m] [Fintype k] [DecidableEq m] [DecidableEq k]
    (A : Matrix m k F) :
    IsDualCheckPair (fromCols A (1 : Matrix m m F)) (fromCols (1 : Matrix k k F) (-Aᵀ)) := by
  ext v
  obtain ⟨x, y, rfl⟩ : ∃ x y, v = Sum.elim x y := ⟨v ∘ Sum.inl, v ∘ Sum.inr, by simp⟩
  rw [LinearMap.mem_ker, mulVecLin_apply, fromCols_mulVec_sumElim, one_mulVec, neg_mulVec,
    ← sub_eq_add_neg, sub_eq_zero, mem_dualCode_iff]
  refine ⟨fun h u hu => ?_, fun h => ?_⟩
  · obtain ⟨a, b, rfl⟩ : ∃ a b, u = Sum.elim a b := ⟨u ∘ Sum.inl, u ∘ Sum.inr, by simp⟩
    rw [LinearMap.mem_ker, mulVecLin_apply, fromCols_mulVec_sumElim, one_mulVec] at hu
    rw [Fintype.sum_sum_type]
    change a ⬝ᵥ x + b ⬝ᵥ y = 0
    rw [h, dotProduct_mulVec, vecMul_transpose, ← add_dotProduct, hu, zero_dotProduct]
  · refine dotProduct_eq _ _ fun a => ?_
    have := h (Sum.elim a (-(A *ᵥ a))) (by
      rw [LinearMap.mem_ker, mulVecLin_apply, fromCols_mulVec_sumElim, one_mulVec, add_neg_cancel])
    rw [Fintype.sum_sum_type] at this
    change a ⬝ᵥ x + -(A *ᵥ a) ⬝ᵥ y = 0 at this
    rw [neg_dotProduct, ← sub_eq_add_neg, sub_eq_zero] at this
    rw [dotProduct_comm, this, dotProduct_comm (Aᵀ *ᵥ y), dotProduct_mulVec, vecMul_transpose]

/-- Example. The Hamming code of length `7` and the simplex code are dual to each other. -/
theorem isDualCheckPair_hamming :
    IsDualCheckPair (F := ZMod 2)
      (fromCols !![1, 1, 0, 1; 1, 0, 1, 1; 0, 1, 1, 1] (1 : Matrix (Fin 3) (Fin 3) (ZMod 2)))
      (fromCols (1 : Matrix (Fin 4) (Fin 4) (ZMod 2)) !![1, 1, 0; 1, 0, 1; 0, 1, 1; 1, 1, 1]) := by
  convert isDualCheckPair_standard (F := ZMod 2) !![1, 1, 0, 1; 1, 0, 1, 1; 0, 1, 1, 1]
  decide

/-- Example. The binary repetition code of length `2` is its own dual. -/
theorem dualCode_span_one_one :
    dualCode (Submodule.span (ZMod 2) {![1, 1]}) = Submodule.span (ZMod 2) {![1, 1]} := by
  ext v
  rw [mem_dualCode_iff, Submodule.mem_span_singleton]
  refine ⟨fun h => ⟨v 0, ?_⟩, ?_⟩
  · have := h _ (Submodule.mem_span_singleton_self _)
    clear h
    revert v
    decide
  · rintro ⟨a, rfl⟩ u hu
    obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.1 hu
    clear hu
    revert a b
    decide

/-- Value. The dual of the binary code spanned by `(1, 0)` is spanned by `(0, 1)`. -/
theorem dualCode_span_one_zero :
    dualCode (Submodule.span (ZMod 2) {![1, 0]}) = Submodule.span (ZMod 2) {![0, 1]} := by
  ext v
  rw [mem_dualCode_iff, Submodule.mem_span_singleton]
  refine ⟨fun h => ⟨v 1, ?_⟩, ?_⟩
  · have := h _ (Submodule.mem_span_singleton_self _)
    clear h
    revert v
    decide
  · rintro ⟨a, rfl⟩ u hu
    obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.1 hu
    clear hu
    revert a b
    decide

/-- Example. The dual of the repetition code consists of the words of sum zero. -/
theorem mem_dualCode_repetition (v : ι → F) :
    v ∈ dualCode (Submodule.span F {fun _ => 1}) ↔ ∑ i, v i = 0 := by
  rw [mem_dualCode_iff]
  refine ⟨fun h => by simpa using h _ (Submodule.mem_span_singleton_self _), fun h u hu => ?_⟩
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hu
  simp [← Finset.mul_sum, h]

/-- Non-example. The rows `(1, 1, 0)` and `(0, 0, 1)` are orthogonal, but the two codes with these
check matrices are not dual to each other, as their dimensions add up to `4`. -/
theorem not_isDualCheckPair :
    ¬ IsDualCheckPair (F := ZMod 2) !![1, 1, 0] !![0, 0, 1] := by
  intro h
  have h1 : ![1, 0, 0] ∈
      dualCode (LinearMap.ker (!![1, 1, 0] : Matrix _ _ (ZMod 2)).mulVecLin) := by
    rw [← h, LinearMap.mem_ker]
    decide
  have := h1 ![1, 1, 0] (by rw [LinearMap.mem_ker]; decide)
  revert this
  decide

end DualCodeSanity

end Published.Coding
