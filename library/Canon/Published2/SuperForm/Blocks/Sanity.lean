/-
Tests for the block description of the orthosymplectic matrices.
-/
import Canon.Published2.SuperForm.Blocks
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Tests for the block description of the orthosymplectic matrices

The matrix that belongs to three given blocks, the even and the odd matrices, the symplectic block,
and the dimension of `osp(1|2)`.
-/

namespace Published2.SuperForm.BlocksSanity

open Matrix LieSuperalgebraB

variable {R : Type*} [CommRing R] {m n : ℕ}

/-- Value. The orthosymplectic matrix that belongs to `A`, `S` and `C`. -/
theorem coe_ospBlockEquiv_symm (A : LieAlgebra.Orthogonal.so (Fin m) R)
    (S : selfAdjointMatricesSubmodule (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R))
    (C : Matrix (Fin n ⊕ Fin n) (Fin m) R) :
    ((ospBlockEquiv R m n).symm (A, S, C) : Matrix _ _ R) =
      fromBlocks A (-(Cᵀ * J (Fin n) R)) C (-(J (Fin n) R * S)) :=
  rfl

/-- Value. The odd matrix of `osp(1|2)` with third block `(1, 0)ᵀ` sends the even basis vector to
the first odd one and the second odd basis vector to the even one. -/
theorem ospBlockEquiv_symm_odd :
    let X := (ospBlockEquiv ℚ 1 1).symm (0, 0, of (Sum.elim (fun _ _ => 1) (fun _ _ => 0)))
    X.1 (.inr (.inl 0)) (.inl 0) = 1 ∧ X.1 (.inl 0) (.inr (.inr 0)) = 1 := by
  intro X
  have hX : X.1 = _ := coe_ospBlockEquiv_symm _ _ _
  rw [hX]
  simp [J, mul_apply]

/-- Value. The matrix of `osp(0|2)` with symmetric block `[1, 0; 0, 0]` sends the first basis vector
to minus the second one. -/
theorem ospBlockEquiv_symm_even
    (S : selfAdjointMatricesSubmodule (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℚ))
    (hS : S.1 = fromBlocks 1 0 0 0) :
    ((ospBlockEquiv ℚ 0 1).symm (0, S, 0)).1 (.inr (.inr 0)) (.inr (.inl 0)) = -1 := by
  rw [coe_ospBlockEquiv_symm, hS]
  simp [J, fromBlocks_multiply]

/-- Property. An orthosymplectic matrix is even exactly when its third block is zero. -/
theorem mem_parityPart_zero_iff (X : ospSubmodule R m n) :
    (X : Matrix _ _ R) ∈ parityPart (blockParity (Fin m) (Fin n ⊕ Fin n)) 0 ↔
      (ospBlockEquiv R m n X).2.2 = 0 := by
  have h11 : ((1 : ZMod 2) + 1) = 0 := by decide
  obtain ⟨⟨A, S, C⟩, rfl⟩ := (ospBlockEquiv R m n).symm.surjective X
  rw [LinearEquiv.apply_symm_apply, coe_ospBlockEquiv_symm]
  refine ⟨fun h => Matrix.ext fun i j => h (.inr i) (.inl j) (by simp [blockParity]), ?_⟩
  rintro (rfl : C = 0) (a | a) (b | b) hab <;> simp_all [blockParity]

/-- Property. An orthosymplectic matrix is odd exactly when its first two blocks are zero. -/
theorem mem_parityPart_one_iff (X : ospSubmodule R m n) :
    (X : Matrix _ _ R) ∈ parityPart (blockParity (Fin m) (Fin n ⊕ Fin n)) 1 ↔
      (ospBlockEquiv R m n X).1 = 0 ∧ (ospBlockEquiv R m n X).2.1 = 0 := by
  have h11 : ((1 : ZMod 2) + 1) ≠ 1 := by decide
  obtain ⟨⟨A, S, C⟩, rfl⟩ := (ospBlockEquiv R m n).symm.surjective X
  rw [LinearEquiv.apply_symm_apply, coe_ospBlockEquiv_symm]
  constructor
  · intro h
    have hS : -(J (Fin n) R * S) = 0 := Matrix.ext fun i j => h (.inr i) (.inr j) h11
    refine ⟨Subtype.ext (Matrix.ext fun i j => h (.inl i) (.inl j) (by simp [blockParity])),
      Subtype.ext ?_⟩
    have h2 := congrArg (J (Fin n) R * ·) hS
    simpa [← mul_assoc, J_squared] using h2
  · rintro ⟨h1, h2⟩ (a | a) (b | b) hab <;> simp_all [blockParity]

private lemma transpose_eq {κ : Type*} [Fintype κ] [DecidableEq κ]
    (S : selfAdjointMatricesSubmodule (1 : Matrix κ κ R)) : S.1ᵀ = S.1 := by
  have h := (mem_selfAdjointMatricesSubmodule _ _).1 S.2
  simpa [Matrix.IsSelfAdjoint, IsAdjointPair] using h

/-- Link. The lower right block of an orthosymplectic matrix belongs to `sp(2n)`. -/
theorem toBlocks₂₂_mem_sp (X : ospSubmodule R m n) :
    toBlocks₂₂ (n := Fin m) (l := Fin m) X.1 ∈ LieAlgebra.Symplectic.sp (Fin n) R := by
  obtain ⟨⟨A, S, C⟩, rfl⟩ := (ospBlockEquiv R m n).symm.surjective X
  rw [coe_ospBlockEquiv_symm, toBlocks_fromBlocks₂₂, LieAlgebra.Symplectic.sp,
    mem_skewAdjointMatricesLieSubalgebra, mem_skewAdjointMatricesSubmodule]
  simp [Matrix.IsSkewAdjoint, IsAdjointPair, transpose_eq S, J_transpose, mul_assoc, J_squared]
  simp [← mul_assoc, J_squared]

/-- Value. The dimension of `osp(1|2)` is `5`. -/
theorem finrank_ospSubmodule_one_two : Module.finrank ℚ (ospSubmodule ℚ 1 1) = 5 := by
  let e : selfAdjointMatricesSubmodule (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℚ) ≃ₗ[ℚ]
      (Fin 3 → ℚ) :=
    { toFun := fun S => ![S.1 (.inl 0) (.inl 0), S.1 (.inl 0) (.inr 0), S.1 (.inr 0) (.inr 0)]
      map_add' := fun S T => by ext i; fin_cases i <;> rfl
      map_smul' := fun c S => by ext i; fin_cases i <;> rfl
      invFun := fun v => ⟨fromBlocks !![v 0] !![v 1] !![v 1] !![v 2], by
        have h : ∀ x : ℚ, !![x]ᵀ = !![x] := fun x => by ext i j; fin_cases i; fin_cases j; rfl
        simp [Matrix.IsSelfAdjoint, IsAdjointPair, fromBlocks_transpose, h]⟩
      left_inv := fun S => by
        have h : S.1 (.inr 0) (.inl 0) = S.1 (.inl 0) (.inr 0) :=
          congrFun (congrFun (transpose_eq S) _) _
        ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> simp [h]
      right_inv := fun v => by ext i; fin_cases i <;> rfl }
  rw [(ospBlockEquiv ℚ 1 1).finrank_eq, Module.finrank_prod, Module.finrank_prod, e.finrank_eq]
  have : Subsingleton (LieAlgebra.Orthogonal.so (Fin 1) ℚ) := ⟨fun A B => by
    have zero : ∀ A : LieAlgebra.Orthogonal.so (Fin 1) ℚ, A = 0 := fun A => Subtype.ext <| by
      have h := congrFun (congrFun ((LieAlgebra.Orthogonal.mem_so _ _ _).1 A.2) 0) 0
      ext i j
      fin_cases i
      fin_cases j
      exact self_eq_neg.1 h
    rw [zero A, zero B]⟩
  rw [Module.finrank_zero_of_subsingleton, Module.finrank_matrix]
  simp

end Published2.SuperForm.BlocksSanity
