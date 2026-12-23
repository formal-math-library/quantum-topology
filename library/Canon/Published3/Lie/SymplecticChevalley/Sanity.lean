/-
Tests for the Chevalley generators of the symplectic Lie algebra.
-/
import Canon.Published3.Lie.SymplecticChevalley
import Canon.Lemmas.RootSystem.CartanDet
import Canon.Lemmas.RootSystem.FiniteTypeExamples
import Mathlib.Algebra.Lie.Basis.Basic

/-!
# Tests for the Chevalley generators of `sp(2n)`

* Values: the generators of `sp(2)` and `sp(4)`.
* The relations of Chevalley: `[h_i, h_j] = 0`, `[h_j, e_i] = a_ij e_i` and `[h_j, f_i] = -a_ij f_i`
  with the Cartan matrix `a` of type `C_n`, `[e_i, f_i] = h_i` and `[e_i, f_j] = 0` for `i ≠ j`.
* The generators `e_i` and `f_i` generate `sp(2n)`, and the `h_i` are linearly independent.  So they
  form a basis in the sense of Mathlib with the Cartan matrix of type `C_n` (`exists_basis`).
-/

namespace Published3.SymplecticSanity

open Matrix LieAlgebra.Symplectic Symplectic

variable {R : Type*} [CommRing R]

/-! ### The blocks of a matrix of `sp(2n)` -/

section Blocks

variable {n : Type*} [Fintype n] [DecidableEq n]

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Every matrix of `sp(2n)` has the blocks `A`, `B`, `C`, `-Aᵀ` with symmetric `B` and `C`. -/
theorem exists_eq_ofBlocks (X : sp n R) :
    ∃ (A B C : Matrix n n R) (hB : Bᵀ = B) (hC : Cᵀ = C), X = ofBlocks A B C hB hC := by
  obtain ⟨X, hX⟩ := X
  have h := hX
  rw [sp, mem_skewAdjointMatricesLieSubalgebra, mem_skewAdjointMatricesSubmodule,
    Matrix.IsSkewAdjoint, Matrix.IsAdjointPair, Matrix.J, ← fromBlocks_toBlocks X,
    fromBlocks_transpose, fromBlocks_neg, fromBlocks_multiply, fromBlocks_multiply] at h
  simp only [Matrix.mul_zero, Matrix.mul_one, Matrix.zero_mul, Matrix.one_mul, zero_add, add_zero,
    Matrix.mul_neg, Matrix.neg_mul, neg_neg, neg_zero, fromBlocks_inj] at h
  obtain ⟨h1, h2, -, h4⟩ := h
  refine ⟨X.toBlocks₁₁, X.toBlocks₁₂, X.toBlocks₂₁, neg_injective h4, h1, Subtype.ext ?_⟩
  exact (fromBlocks_toBlocks X).symm.trans (congrArg (fromBlocks _ _ _) h2.symm)

/-- The bracket of two matrices of `sp(2n)` in blocks. -/
theorem lie_ofBlocks {A B C A' B' C' A₂ B₂ C₂ : Matrix n n R} (hB : Bᵀ = B) (hC : Cᵀ = C)
    (hB' : B'ᵀ = B') (hC' : C'ᵀ = C') (hB₂ : B₂ᵀ = B₂) (hC₂ : C₂ᵀ = C₂)
    (h1 : A * A' - A' * A + B * C' - B' * C = A₂)
    (h2 : A * B' + B' * Aᵀ - A' * B - B * A'ᵀ = B₂)
    (h3 : C * A' + A'ᵀ * C - C' * A - Aᵀ * C' = C₂) :
    ⁅ofBlocks A B C hB hC, ofBlocks A' B' C' hB' hC'⁆ = ofBlocks A₂ B₂ C₂ hB₂ hC₂ := by
  subst h1 h2 h3
  refine Subtype.ext ?_
  rw [LieSubalgebra.coe_bracket, Ring.lie_def, ofBlocks, ofBlocks, ofBlocks, fromBlocks_multiply,
    fromBlocks_multiply, sub_eq_add_neg, fromBlocks_neg, fromBlocks_add, fromBlocks_inj]
  simp only [transpose_sub, transpose_add, transpose_mul, hB, hC, hB', hC',
    Matrix.mul_neg, Matrix.neg_mul, neg_neg]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> abel

/-- Multiples in blocks. -/
theorem smul_ofBlocks (c : R) {A B C : Matrix n n R} (hB : Bᵀ = B) (hC : Cᵀ = C) :
    c • ofBlocks A B C hB hC = ofBlocks (c • A) (c • B) (c • C) (by rw [transpose_smul, hB])
      (by rw [transpose_smul, hC]) := by
  refine Subtype.ext ?_
  change c • fromBlocks A B C (-Aᵀ) = fromBlocks (c • A) (c • B) (c • C) (-(c • A)ᵀ)
  rw [fromBlocks_smul, transpose_smul, smul_neg]

/-- Sums in blocks. -/
theorem add_ofBlocks {A B C A' B' C' : Matrix n n R} (hB : Bᵀ = B) (hC : Cᵀ = C)
    (hB' : B'ᵀ = B') (hC' : C'ᵀ = C') :
    ofBlocks A B C hB hC + ofBlocks A' B' C' hB' hC' =
      ofBlocks (A + A') (B + B') (C + C') (by rw [transpose_add, hB, hB'])
        (by rw [transpose_add, hC, hC']) := by
  refine Subtype.ext ?_
  change fromBlocks A B C (-Aᵀ) + fromBlocks A' B' C' (-A'ᵀ) = fromBlocks _ _ _ (-(A + A')ᵀ)
  rw [fromBlocks_add, transpose_add, neg_add]

/-- A diagonal matrix times a matrix unit. -/
theorem diagonal_mul_single (d : n → R) (a b : n) :
    diagonal d * single a b 1 = single a b (d a) := by
  ext i j
  rw [diagonal_mul, single_apply, single_apply]
  split_ifs with h <;> simp [h]

/-- A matrix unit times a diagonal matrix. -/
theorem single_mul_diagonal (d : n → R) (a b : n) :
    single a b 1 * diagonal d = single a b (d b) := by
  ext i j
  rw [mul_diagonal, single_apply, single_apply]
  split_ifs with h <;> simp [h]

/-- The matrix with `E_ab` in the upper left block is a root vector of `ε_a - ε_b`. -/
theorem lie_diagonal_left (d : n → R) (a b : n) :
    ⁅ofBlocks (diagonal d) 0 0 transpose_zero transpose_zero,
      ofBlocks (single a b 1) 0 0 transpose_zero transpose_zero⁆ =
    (d a - d b) • ofBlocks (single a b (1 : R)) 0 0 transpose_zero transpose_zero := by
  rw [smul_ofBlocks]
  refine lie_ofBlocks _ _ _ _ _ _ ?_ (by simp) (by simp)
  rw [diagonal_mul_single, single_mul_diagonal, smul_single, smul_eq_mul, mul_one]
  simp [sub_eq_add_neg, single_add, single_neg]

/-- The matrix with `E_aa` in the upper right block is a root vector of `2 ε_a`. -/
theorem lie_diagonal_upper (d : n → R) (a : n) :
    ⁅ofBlocks (diagonal d) 0 0 transpose_zero transpose_zero,
      ofBlocks 0 (single a a 1) 0 (transpose_single _ _ _) transpose_zero⁆ =
    (2 * d a) • ofBlocks 0 (single a a (1 : R)) 0 (transpose_single _ _ _) transpose_zero := by
  rw [smul_ofBlocks]
  refine lie_ofBlocks _ _ _ _ _ _ (by simp) ?_ (by simp)
  rw [diagonal_transpose, diagonal_mul_single, single_mul_diagonal, smul_single, smul_eq_mul,
    mul_one, two_mul, single_add]
  simp

/-- The matrix with `E_aa` in the lower left block is a root vector of `-2 ε_a`. -/
theorem lie_diagonal_lower (d : n → R) (a : n) :
    ⁅ofBlocks (diagonal d) 0 0 transpose_zero transpose_zero,
      ofBlocks 0 0 (single a a 1) transpose_zero (transpose_single _ _ _)⁆ =
    (-(2 * d a)) • ofBlocks 0 0 (single a a (1 : R)) transpose_zero (transpose_single _ _ _) := by
  rw [smul_ofBlocks]
  refine lie_ofBlocks _ _ _ _ _ _ (by simp) (by simp) ?_
  rw [diagonal_transpose, diagonal_mul_single, single_mul_diagonal, smul_single, smul_eq_mul,
    mul_one, two_mul, neg_add, single_add, ← single_neg]
  simp [sub_eq_add_neg]

/-- The zero matrix in blocks. -/
theorem zero_eq_ofBlocks : (0 : sp n R) = ofBlocks 0 0 0 transpose_zero transpose_zero := by
  refine Subtype.ext ?_
  change 0 = fromBlocks 0 0 0 (-0ᵀ)
  rw [transpose_zero, neg_zero, fromBlocks_zero]

end Blocks

/-! ### Values -/

/-- The generators of `sp(2) = sl(2)` are the standard ones. -/
theorem chevalley_two :
    (chevalleyE ℤ (0 : Fin 1)).1 = fromBlocks 0 1 0 0 ∧
      (chevalleyF ℤ (0 : Fin 1)).1 = fromBlocks 0 0 1 0 ∧
      (chevalleyH ℤ (0 : Fin 1)).1 = fromBlocks 1 0 0 (-1) := by
  decide

/-- The root vectors `e_0` and `e_1` of `sp(4)`, for the short root `ε_0 - ε_1` and the long root
`2 ε_1`. -/
theorem chevalleyE_four :
    (chevalleyE ℤ (0 : Fin 2)).1 = fromBlocks !![0, 1; 0, 0] 0 0 !![0, 0; -1, 0] ∧
      (chevalleyE ℤ (1 : Fin 2)).1 = fromBlocks 0 !![0, 0; 0, 1] 0 0 := by
  decide

/-- The root vectors `f_0` and `f_1` of `sp(4)`. -/
theorem chevalleyF_four :
    (chevalleyF ℤ (0 : Fin 2)).1 = fromBlocks !![0, 0; 1, 0] 0 0 !![0, -1; 0, 0] ∧
      (chevalleyF ℤ (1 : Fin 2)).1 = fromBlocks 0 0 !![0, 0; 0, 1] 0 := by
  decide

/-- The coroots of `sp(4)` are the diagonal matrices with the entries `1, -1, -1, 1` and
`0, 1, 0, -1`. -/
theorem chevalleyH_four :
    (chevalleyH ℤ (0 : Fin 2)).1 = diagonal (Sum.elim ![1, -1] ![-1, 1]) ∧
      (chevalleyH ℤ (1 : Fin 2)).1 = diagonal (Sum.elim ![0, 1] ![0, -1]) := by
  decide

/-! ### The relations -/

variable {k : ℕ}

/-- The coroot of a short simple root is diagonal. -/
theorem chevalleyH_castSucc (j : Fin k) : chevalleyH R j.castSucc =
    ofBlocks (diagonal (Pi.single j.castSucc 1 - Pi.single j.succ 1)) 0 0 transpose_zero
      transpose_zero := by
  rw [chevalleyH, Fin.lastCases_castSucc]
  congr 1
  rw [← diagonal_single, ← diagonal_single, diagonal_sub]
  rfl

/-- The coroot of the long simple root is diagonal. -/
theorem chevalleyH_last : chevalleyH R (Fin.last k) =
    ofBlocks (diagonal (Pi.single (Fin.last k) 1)) 0 0 transpose_zero transpose_zero := by
  rw [chevalleyH, Fin.lastCases_last]
  congr 1
  rw [← diagonal_single]

/-- The elements `h_i` are diagonal. -/
theorem exists_chevalleyH_eq_diagonal (j : Fin (k + 1)) : ∃ d : Fin (k + 1) → R,
    chevalleyH R j = ofBlocks (diagonal d) 0 0 transpose_zero transpose_zero := by
  induction j using Fin.lastCases with
  | last => exact ⟨_, chevalleyH_last⟩
  | cast j => exact ⟨_, chevalleyH_castSucc j⟩

/-- The relation `[h_j, e_i] = a_ij e_i` for the Cartan matrix of type `C_n`. -/
theorem lie_chevalleyH_chevalleyE (i j : Fin (k + 1)) :
    ⁅chevalleyH R j, chevalleyE R i⁆ = CartanMatrix.C (k + 1) i j • chevalleyE R i := by
  rw [← Int.cast_smul_eq_zsmul R]
  induction j using Fin.lastCases with
  | last =>
    rw [chevalleyH_last]
    induction i using Fin.lastCases with
    | last =>
      rw [chevalleyE, Fin.lastCases_last, lie_diagonal_upper]
      congr 1
      simp [CartanMatrix.C]
    | cast i =>
      rw [chevalleyE, Fin.lastCases_castSucc, lie_diagonal_left]
      congr 1
      simp [CartanMatrix.C, Pi.single_apply, Fin.ext_iff]
      split_ifs <;> first | (exfalso; omega) | norm_num
  | cast j =>
    rw [chevalleyH_castSucc]
    induction i using Fin.lastCases with
    | last =>
      rw [chevalleyE, Fin.lastCases_last, lie_diagonal_upper]
      congr 1
      simp [CartanMatrix.C, Pi.single_apply, Fin.ext_iff]
      split_ifs <;> first | (exfalso; omega) | norm_num
    | cast i =>
      rw [chevalleyE, Fin.lastCases_castSucc, lie_diagonal_left]
      congr 1
      simp [CartanMatrix.C, Pi.single_apply, Fin.ext_iff]
      split_ifs <;> first | (exfalso; omega) | norm_num

/-- The relation `[h_j, f_i] = -a_ij f_i` for the Cartan matrix of type `C_n`. -/
theorem lie_chevalleyH_chevalleyF (i j : Fin (k + 1)) :
    ⁅chevalleyH R j, chevalleyF R i⁆ = -CartanMatrix.C (k + 1) i j • chevalleyF R i := by
  rw [← Int.cast_smul_eq_zsmul R]
  induction j using Fin.lastCases with
  | last =>
    rw [chevalleyH_last]
    induction i using Fin.lastCases with
    | last =>
      rw [chevalleyF, Fin.lastCases_last, lie_diagonal_lower]
      congr 1
      simp [CartanMatrix.C]
    | cast i =>
      rw [chevalleyF, Fin.lastCases_castSucc, lie_diagonal_left]
      congr 1
      simp [CartanMatrix.C, Pi.single_apply, Fin.ext_iff]
      split_ifs <;> first | (exfalso; omega) | norm_num
  | cast j =>
    rw [chevalleyH_castSucc]
    induction i using Fin.lastCases with
    | last =>
      rw [chevalleyF, Fin.lastCases_last, lie_diagonal_lower]
      congr 1
      simp [CartanMatrix.C, Pi.single_apply, Fin.ext_iff]
      split_ifs <;> first | (exfalso; omega) | norm_num
    | cast i =>
      rw [chevalleyF, Fin.lastCases_castSucc, lie_diagonal_left]
      congr 1
      simp [CartanMatrix.C, Pi.single_apply, Fin.ext_iff]
      split_ifs <;> first | (exfalso; omega) | norm_num

/-- The relation `[e_i, f_i] = h_i`. -/
theorem lie_chevalleyE_chevalleyF (i : Fin (k + 1)) :
    ⁅chevalleyE R i, chevalleyF R i⁆ = chevalleyH R i := by
  induction i using Fin.lastCases with
  | last =>
    rw [chevalleyE, chevalleyF, chevalleyH, Fin.lastCases_last, Fin.lastCases_last,
      Fin.lastCases_last]
    exact lie_ofBlocks _ _ _ _ _ _ (by simp) (by simp) (by simp)
  | cast i =>
    rw [chevalleyE, chevalleyF, chevalleyH, Fin.lastCases_castSucc, Fin.lastCases_castSucc,
      Fin.lastCases_castSucc]
    exact lie_ofBlocks _ _ _ _ _ _ (by simp) (by simp) (by simp)

/-- The relation `[e_i, f_j] = 0` for `i ≠ j`. -/
theorem lie_chevalleyE_chevalleyF_of_ne {i j : Fin (k + 1)} (h : i ≠ j) :
    ⁅chevalleyE R i, chevalleyF R j⁆ = 0 := by
  rw [zero_eq_ofBlocks]
  induction i using Fin.lastCases with
  | last =>
    induction j using Fin.lastCases with
    | last => exact absurd rfl h
    | cast j =>
      rw [chevalleyE, chevalleyF, Fin.lastCases_last, Fin.lastCases_castSucc]
      refine lie_ofBlocks _ _ _ _ _ _ (by simp) ?_ (by simp)
      simp [single_mul_single_of_ne, h, h.symm]
  | cast i =>
    induction j using Fin.lastCases with
    | last =>
      rw [chevalleyE, chevalleyF, Fin.lastCases_last, Fin.lastCases_castSucc]
      refine lie_ofBlocks _ _ _ _ _ _ (by simp) (by simp) ?_
      simp [single_mul_single_of_ne, h, h.symm]
    | cast j =>
      rw [chevalleyE, chevalleyF, Fin.lastCases_castSucc, Fin.lastCases_castSucc]
      refine lie_ofBlocks _ _ _ _ _ _ ?_ (by simp) (by simp)
      have h' : i.succ ≠ j.succ := fun e => h (congrArg Fin.castSucc (Fin.succ_injective _ e))
      simp [single_mul_single_of_ne, h.symm, h']

/-! ### The algebra that they generate -/

section Span

open LieSubalgebra

variable {S : LieSubalgebra R (sp (Fin (k + 1)) R)}

/-- A subalgebra that holds all `e_i` and `f_i` holds the matrices with the blocks `A`, `0`, `0`,
`-Aᵀ`. -/
theorem gl_mem (hE : ∀ i, chevalleyE R i ∈ S) (hF : ∀ i, chevalleyF R i ∈ S)
    (A : Matrix (Fin (k + 1)) (Fin (k + 1)) R) :
    ofBlocks A 0 0 transpose_zero transpose_zero ∈ S := by
  have hH (i : Fin (k + 1)) : chevalleyH R i ∈ S :=
    lie_chevalleyE_chevalleyF (R := R) i ▸ S.lie_mem (hE i) (hF i)
  -- the matrix units on the diagonal
  have hd (i : Fin (k + 1)) :
      ofBlocks (single i i (1 : R)) 0 0 transpose_zero transpose_zero ∈ S := by
    induction i using Fin.reverseInduction with
    | last => simpa [chevalleyH] using hH (Fin.last k)
    | cast i ih =>
      have h := S.add_mem (hH i.castSucc) ih
      rw [chevalleyH, Fin.lastCases_castSucc, add_ofBlocks] at h
      simpa using h
  -- products of matrix units
  have ht {i j l : Fin (k + 1)}
      (h1 : ofBlocks (single i j (1 : R)) 0 0 transpose_zero transpose_zero ∈ S)
      (h2 : ofBlocks (single j l (1 : R)) 0 0 transpose_zero transpose_zero ∈ S) :
      ofBlocks (single i l (1 : R)) 0 0 transpose_zero transpose_zero ∈ S := by
    by_cases h : i = l
    · exact h ▸ hd i
    · have h3 := S.lie_mem h1 h2
      rwa [lie_ofBlocks (A₂ := single i l (1 : R)) (B₂ := 0) (C₂ := 0) _ _ _ _ transpose_zero
        transpose_zero (by simp [single_mul_single_of_ne, Ne.symm h]) (by simp) (by simp)] at h3
  have h0 (i : Fin (k + 1)) :
      ofBlocks (single 0 i (1 : R)) 0 0 transpose_zero transpose_zero ∈ S ∧
        ofBlocks (single i 0 (1 : R)) 0 0 transpose_zero transpose_zero ∈ S := by
    induction i using Fin.induction with
    | zero => exact ⟨hd 0, hd 0⟩
    | succ i ih =>
      exact ⟨ht ih.1 (by simpa [chevalleyE] using hE i.castSucc),
        ht (by simpa [chevalleyF] using hF i.castSucc) ih.2⟩
  induction A using Matrix.induction_on' with
  | h_zero => simp [← zero_eq_ofBlocks]
  | h_add A B hA hB => simpa [add_ofBlocks] using S.add_mem hA hB
  | h_std_basis i j x =>
    have := S.smul_mem x (ht (h0 i).2 (h0 j).1)
    simpa [smul_ofBlocks, smul_single] using this

/-- A subalgebra that holds all `e_i` and `f_i` holds the matrices whose only nonzero block is a
symmetric one, off the diagonal. -/
theorem symm_mem [Invertible (2 : R)] (hE : ∀ i, chevalleyE R i ∈ S)
    (hF : ∀ i, chevalleyF R i ∈ S) {B : Matrix (Fin (k + 1)) (Fin (k + 1)) R} (hB : Bᵀ = B) :
    ofBlocks 0 B 0 hB transpose_zero ∈ S ∧ ofBlocks 0 0 B transpose_zero hB ∈ S := by
  have hs (A : Matrix (Fin (k + 1)) (Fin (k + 1)) R) : (A + Aᵀ)ᵀ = A + Aᵀ := by
    rw [transpose_add, transpose_transpose, add_comm Aᵀ A]
  -- the sums `E_ij + E_ji` with `j = k`, then with any `j`
  have h1 (i : Fin (k + 1)) :
      ofBlocks 0 (single i (Fin.last k) (1 : R) + (single i (Fin.last k) 1)ᵀ) 0 (hs _)
          transpose_zero ∈ S ∧
        ofBlocks 0 0 (single i (Fin.last k) (1 : R) + (single i (Fin.last k) 1)ᵀ) transpose_zero
          (hs _) ∈ S := by
    have hu := S.lie_mem (gl_mem hE hF (single i (Fin.last k) 1))
      (show ofBlocks 0 (single (Fin.last k) (Fin.last k) (1 : R)) 0 (transpose_single _ _ _)
        transpose_zero ∈ S by simpa [chevalleyE] using hE (Fin.last k))
    have hl := S.lie_mem (gl_mem hE hF (-single (Fin.last k) i 1))
      (show ofBlocks 0 0 (single (Fin.last k) (Fin.last k) (1 : R)) transpose_zero
        (transpose_single _ _ _) ∈ S by simpa [chevalleyF] using hF (Fin.last k))
    rw [lie_ofBlocks (hB₂ := hs (single i (Fin.last k) (1 : R))) (hC₂ := transpose_zero)
      (A₂ := 0) _ _ _ _ (by simp) (by simp) (by simp)] at hu
    rw [lie_ofBlocks (hC₂ := hs (single i (Fin.last k) (1 : R))) (hB₂ := transpose_zero)
      (A₂ := 0) _ _ _ _ (by simp) (by simp) (by simp [add_comm])] at hl
    exact ⟨hu, hl⟩
  have h2 (i j : Fin (k + 1)) :
      ofBlocks 0 (single i j (1 : R) + (single i j 1)ᵀ) 0 (hs _) transpose_zero ∈ S ∧
        ofBlocks 0 0 (single i j (1 : R) + (single i j 1)ᵀ) transpose_zero (hs _) ∈ S := by
    by_cases hj : j = Fin.last k
    · exact hj ▸ h1 i
    · have hu := S.lie_mem (gl_mem hE hF (single i (Fin.last k) 1)) (h1 j).1
      have hl := S.lie_mem (gl_mem hE hF (-single (Fin.last k) i 1)) (h1 j).2
      rw [lie_ofBlocks (hB₂ := hs (single i j (1 : R))) (hC₂ := transpose_zero)
        (A₂ := 0) _ _ _ _ (by simp)
        (by simp [mul_add, add_mul, single_mul_single_of_ne, hj, Ne.symm hj]) (by simp)] at hu
      rw [lie_ofBlocks (hC₂ := hs (single i j (1 : R))) (hB₂ := transpose_zero)
        (A₂ := 0) _ _ _ _ (by simp) (by simp)
        (by simp [mul_add, add_mul, single_mul_single_of_ne, hj, Ne.symm hj, add_comm])] at hl
      exact ⟨hu, hl⟩
  have h3 (A : Matrix (Fin (k + 1)) (Fin (k + 1)) R) :
      ofBlocks 0 (A + Aᵀ) 0 (hs A) transpose_zero ∈ S ∧
        ofBlocks 0 0 (A + Aᵀ) transpose_zero (hs A) ∈ S := by
    induction A using Matrix.induction_on' with
    | h_zero => simp [← zero_eq_ofBlocks]
    | h_add A B hA hB =>
      have hu := S.add_mem hA.1 hB.1
      have hl := S.add_mem hA.2 hB.2
      rw [add_ofBlocks] at hu hl
      exact ⟨by simpa [add_add_add_comm] using hu, by simpa [add_add_add_comm] using hl⟩
    | h_std_basis i j x =>
      have hu := S.smul_mem x (h2 i j).1
      have hl := S.smul_mem x (h2 i j).2
      rw [smul_ofBlocks] at hu hl
      exact ⟨by simpa [smul_single] using hu, by simpa [smul_single] using hl⟩
  have h5 : (⅟2 : R) • B + ((⅟2 : R) • B)ᵀ = B := by
    rw [transpose_smul, hB, ← add_smul, invOf_two_add_invOf_two, one_smul]
  simpa only [h5] using h3 ((⅟2 : R) • B)

/-- The elements `e_i` and `f_i` generate `sp(2n)` when `2` is invertible. -/
theorem lieSpan_eq_top [Invertible (2 : R)] :
    lieSpan R (sp (Fin (k + 1)) R) (Set.range (chevalleyE R) ∪ Set.range (chevalleyF R)) = ⊤ := by
  refine eq_top_iff.mpr fun X _ => ?_
  have hE (i : Fin (k + 1)) : chevalleyE R i ∈
      lieSpan R (sp (Fin (k + 1)) R) (Set.range (chevalleyE R) ∪ Set.range (chevalleyF R)) :=
    subset_lieSpan (Or.inl ⟨i, rfl⟩)
  have hF (i : Fin (k + 1)) : chevalleyF R i ∈
      lieSpan R (sp (Fin (k + 1)) R) (Set.range (chevalleyE R) ∪ Set.range (chevalleyF R)) :=
    subset_lieSpan (Or.inr ⟨i, rfl⟩)
  obtain ⟨A, B, C, hB, hC, rfl⟩ := exists_eq_ofBlocks X
  have h := add_mem (add_mem (gl_mem hE hF A) (symm_mem hE hF hB).1) (symm_mem hE hF hC).2
  simpa [add_ofBlocks] using h

end Span

/-- The diagonal entries of `h_i`. -/
theorem chevalleyH_apply (i a : Fin (k + 1)) :
    (chevalleyH R i).1 (Sum.inl a) (Sum.inl a) =
      (if i = a then 1 else 0) - if i.val + 1 = a.val then 1 else 0 := by
  induction i using Fin.lastCases with
  | last =>
    simp [chevalleyH_last, ofBlocks, Pi.single_apply, eq_comm, a.isLt.ne]
  | cast i =>
    simp [chevalleyH_castSucc, ofBlocks, Pi.single_apply, eq_comm, Fin.ext_iff]

/-- The coroots `h_i` are linearly independent. -/
theorem linearIndependent_chevalleyH : LinearIndependent R (chevalleyH R (k := k)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have hcoe (a : Fin (k + 1)) :
      ∑ i, c i * (chevalleyH R i).1 (Sum.inl a) (Sum.inl a) = 0 := by
    have h := congrArg (fun X : sp (Fin (k + 1)) R => X.1 (Sum.inl a) (Sum.inl a)) hc
    simpa [Matrix.sum_apply] using h
  induction i using WellFoundedLT.induction with
  | _ a ih =>
    have h := hcoe a
    simp only [chevalleyH_apply, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, if_true] at h
    rw [Finset.sum_eq_zero, sub_zero] at h
    · exact h
    · intro i _
      split_ifs with hi
      · exact ih i (Fin.lt_def.mpr (by omega))
      · rfl

open LieSubalgebra in
/-- Over a field of characteristic zero the elements `h_i`, `e_i`, `f_i` form a basis of `sp(2n)` in
the sense of Mathlib, whose Cartan matrix is that of type `C_n`. -/
theorem exists_basis (K : Type*) [Field K] [CharZero K] (k : ℕ) :
    ∃ b : LieAlgebra.Basis (Fin (k + 1))
        (lieSpan K (sp (Fin (k + 1)) K) (Set.range (chevalleyH K (k := k)))),
      b.A = CartanMatrix.C (k + 1) ∧ b.h = chevalleyH K ∧ b.e = chevalleyE K ∧
        b.f = chevalleyF K := by
  have hh (i j : Fin (k + 1)) : ⁅chevalleyH K i, chevalleyH K j⁆ = 0 := by
    obtain ⟨d, hd⟩ := exists_chevalleyH_eq_diagonal (R := K) i
    obtain ⟨d', hd'⟩ := exists_chevalleyH_eq_diagonal (R := K) j
    rw [hd, hd', zero_eq_ofBlocks]
    exact lie_ofBlocks _ _ _ _ _ _ (by simp [mul_comm]) (by simp) (by simp)
  refine ⟨{ A := CartanMatrix.C (k + 1), h := chevalleyH K, e := chevalleyE K, f := chevalleyF K
            cartan_eq_lieSpan := rfl
            span_ef := ?_
            linInd := linearIndependent_chevalleyH
            nondegen := ?_
            sl2 := fun i => ⟨?_, lie_chevalleyE_chevalleyF i, ?_, ?_⟩
            lie_h_h := hh
            lie_h_e := lie_chevalleyH_chevalleyE
            lie_h_f := lie_chevalleyH_chevalleyF
            lie_e_f_ne := fun _ _ => lie_chevalleyE_chevalleyF_of_ne }, rfl, rfl, rfl, rfl⟩
  · have : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
    exact lieSpan_eq_top
  · have h := (QuantumGroup.CartanDatum.FiniteTypes.isFiniteType_typeC (k + 1)).det_cartan_pos
    rw [QuantumGroup.CartanDatum.FiniteTypes.typeC, det_transpose] at h
    exact nondegenerate_of_det_ne_zero h.ne'
  · exact linearIndependent_chevalleyH.ne_zero i
  · rw [lie_chevalleyH_chevalleyE, CartanMatrix.C_diag, ofNat_zsmul]
  · rw [lie_chevalleyH_chevalleyF, CartanMatrix.C_diag, neg_smul, ofNat_zsmul]

end Published3.SymplecticSanity
