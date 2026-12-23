/-
The block description of the orthosymplectic matrices.
-/
import Canon.LieSuper.Classical
import Mathlib.LinearAlgebra.Matrix.SesquilinearForm

/-!
# The blocks of an orthosymplectic matrix

A matrix of size `m + 2n` with blocks `[A, B; C, D]` belongs to `osp(m|2n)` exactly when `A` is
skew-symmetric, `J D` is symmetric and `B = -Cᵀ J`.  So it is given by a matrix of `so(m)`, a
symmetric matrix of size `2n` and a matrix with `2n` rows and `m` columns, each of them arbitrary.

## Main definitions

* `Published2.SuperForm.ospBlockEquiv R m n`: the linear isomorphism given by the blocks.
-/

open Matrix LieSuperalgebraB

namespace Published2.SuperForm

variable {R : Type*} [CommRing R] {m n : ℕ}

private lemma mem_ospSubmodule_fromBlocks (A : Matrix (Fin m) (Fin m) R)
    (B : Matrix (Fin m) (Fin n ⊕ Fin n) R) (C : Matrix (Fin n ⊕ Fin n) (Fin m) R)
    (D : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R) :
    fromBlocks A B C D ∈ ospSubmodule R m n ↔
      Aᵀ = -A ∧ B = -(Cᵀ * J (Fin n) R) ∧ (J (Fin n) R * D)ᵀ = J (Fin n) R * D := by
  have h11 : ((1 : ZMod 2) + 1) = 0 := by decide
  have hmem : fromBlocks A B C D ∈ ospSubmodule R m n ↔ (∀ i j, Aᵀ i j + A i j = 0) ∧
      (∀ i j, (Cᵀ * J (Fin n) R) i j + B i j = 0) ∧ (∀ i j, Bᵀ i j - (J (Fin n) R * C) i j = 0) ∧
        ∀ i j, (Dᵀ * J (Fin n) R) i j + (J (Fin n) R * D) i j = 0 := by
    change (∀ a b, _) ↔ _
    simp only [fromBlocks_transpose, ospForm, fromBlocks_multiply, Sum.forall, blockParity]
    simp [ZMod.val_one, h11, forall_and, ← sub_eq_add_neg]
    tauto
  simp only [hmem, ← Matrix.add_apply, ← Matrix.sub_apply]
  constructor
  · rintro ⟨h1, h2, -, h4⟩
    refine ⟨eq_neg_of_add_eq_zero_left (Matrix.ext h1),
      eq_neg_of_add_eq_zero_right (Matrix.ext h2), ?_⟩
    rw [transpose_mul, J_transpose, mul_neg, neg_eq_iff_add_eq_zero]
    exact Matrix.ext h4
  · rintro ⟨h1, h2, h4⟩
    refine ⟨fun i j => ?_, fun i j => ?_, fun i j => ?_, fun i j => ?_⟩
    · rw [h1, neg_add_cancel, Matrix.zero_apply]
    · rw [h2, add_neg_cancel, Matrix.zero_apply]
    · rw [h2, transpose_neg, transpose_mul, J_transpose, transpose_transpose, Matrix.neg_mul,
        neg_neg, sub_self, Matrix.zero_apply]
    · rw [transpose_mul, J_transpose, mul_neg, neg_eq_iff_add_eq_zero] at h4
      rw [h4, Matrix.zero_apply]

private lemma J_mul_neg_J_mul (S : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R) :
    J (Fin n) R * -(J (Fin n) R * S) = S := by
  rw [mul_neg, ← mul_assoc, J_squared, neg_one_mul, neg_neg]

private lemma mem_selfAdjoint_one (S : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R) :
    S ∈ selfAdjointMatricesSubmodule (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R) ↔ Sᵀ = S := by
  simp [Matrix.IsSelfAdjoint, IsAdjointPair]

/-- The **block description of `osp(m|2n)`**: the linear isomorphism that sends an orthosymplectic
matrix with blocks `[A, B; C, D]` to the skew-symmetric matrix `A`, the symmetric matrix `J D` and
the matrix `C`.  The block `B` is `-Cᵀ J`.

See more: standard textbooks
Convention: `so(m)` are the matrices with `Aᵀ = -A`, over any commutative ring; the orthosymplectic matrices are those of the standard form with the symplectic matrix `J = [0, -1; 1, 0]`. -/
def ospBlockEquiv (R : Type*) [CommRing R] (m n : ℕ) :
    ospSubmodule R m n ≃ₗ[R] LieAlgebra.Orthogonal.so (Fin m) R ×
      selfAdjointMatricesSubmodule (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R) ×
        Matrix (Fin n ⊕ Fin n) (Fin m) R where
  toFun X :=
    have h := (mem_ospSubmodule_fromBlocks _ _ _ _).1 ((fromBlocks_toBlocks X.1).symm ▸ X.2)
    (⟨X.1.toBlocks₁₁, (LieAlgebra.Orthogonal.mem_so _ _ _).2 h.1⟩,
      ⟨J (Fin n) R * X.1.toBlocks₂₂, (mem_selfAdjoint_one _).2 h.2.2⟩, X.1.toBlocks₂₁)
  map_add' X Y := Prod.ext rfl (Prod.ext (Subtype.ext (Matrix.mul_add _ _ _)) rfl)
  map_smul' c X := Prod.ext rfl (Prod.ext (Subtype.ext (Matrix.mul_smul _ c _)) rfl)
  invFun Y := ⟨fromBlocks Y.1 (-(Y.2.2ᵀ * J (Fin n) R)) Y.2.2 (-(J (Fin n) R * Y.2.1)),
    (mem_ospSubmodule_fromBlocks _ _ _ _).2 ⟨(LieAlgebra.Orthogonal.mem_so _ _ _).1 Y.1.2, rfl, by
      rw [J_mul_neg_J_mul, (mem_selfAdjoint_one _).1 Y.2.1.2]⟩⟩
  left_inv X := by
    have h := (mem_ospSubmodule_fromBlocks _ _ _ _).1 ((fromBlocks_toBlocks X.1).symm ▸ X.2)
    refine Subtype.ext (Eq.trans ?_ (fromBlocks_toBlocks X.1))
    refine fromBlocks_inj.2 ⟨rfl, h.2.1.symm, rfl, ?_⟩
    change -(J (Fin n) R * (J (Fin n) R * X.1.toBlocks₂₂)) = X.1.toBlocks₂₂
    rw [← mul_neg, J_mul_neg_J_mul]
  right_inv Y := Prod.ext rfl (Prod.ext (Subtype.ext (J_mul_neg_J_mul _)) rfl)

end Published2.SuperForm
