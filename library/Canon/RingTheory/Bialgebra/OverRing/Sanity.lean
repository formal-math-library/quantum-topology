import Canon.RingTheory.Bialgebra.OverRing
import Mathlib.RingTheory.Bialgebra.MonoidAlgebra
import Mathlib.Data.Matrix.Basis

/-!
# Tests for bialgebras over a commutative ring

The four conditions of the definition as they follow from the structure, the construction of the
structure from a coalgebra whose comultiplication and counit are algebra maps, the ground ring and
the monoid algebra as examples with their values, and algebras that carry no bialgebra structure.
-/

namespace BialgebraOver

open Coalgebra TensorProduct

section Laws

variable {A B : Type*} [CommSemiring A] [Semiring B] [BialgebraOver A B]

/-- Condition (i): the comultiplication is coassociative. -/
theorem coassoc (b : B) :
    TensorProduct.assoc A B B B ((comul (R := A)).rTensor B (comul b)) =
      (comul (R := A)).lTensor B (comul b) :=
  Coalgebra.coassoc_apply b

/-- Condition (i): the counit is a counit on the left, `(ε ⊗ 1) ∘ μ = id` under `A ⊗ B ≅ B`. -/
theorem lid_rTensor_counit_comul (b : B) :
    TensorProduct.lid A B ((counit (R := A)).rTensor B (comul b)) = b := by
  rw [Coalgebra.rTensor_counit_comul, TensorProduct.lid_tmul, one_smul]

/-- Condition (i): the counit is a counit on the right, `(1 ⊗ ε) ∘ μ = id` under `B ⊗ A ≅ B`. -/
theorem rid_lTensor_counit_comul (b : B) :
    TensorProduct.rid A B ((counit (R := A)).lTensor B (comul b)) = b := by
  rw [Coalgebra.lTensor_counit_comul, TensorProduct.rid_tmul, one_smul]

/-- Condition (ii): the unit map `e : A → B` is a unit for the multiplication on both sides. -/
theorem algebraMap_mul_eq_smul (a : A) (b : B) :
    algebraMap A B a * b = a • b ∧ b * algebraMap A B a = a • b :=
  ⟨(Algebra.smul_def a b).symm, by rw [← Algebra.commutes, Algebra.smul_def]⟩

/-- Condition (ii): the multiplication is `A`-bilinear, so that it is a map `m : B ⊗ B → B`. -/
theorem mul'_tmul (b c : B) : LinearMap.mul' A B (b ⊗ₜ[A] c) = b * c :=
  LinearMap.mul'_apply

/-- Condition (iii): the comultiplication is a morphism of algebras into `B ⊗ B`. -/
theorem comul_mul_one (b c : B) :
    comul (R := A) (b * c) = comul b * comul c ∧ comul (R := A) (1 : B) = 1 :=
  ⟨Bialgebra.comul_mul b c, Bialgebra.comul_one⟩

/-- Condition (iii): the counit is a morphism of algebras into `A`. -/
theorem counit_mul_one (b c : B) :
    counit (R := A) (b * c) = counit b * counit c ∧ counit (R := A) (1 : B) = 1 :=
  ⟨Bialgebra.counit_mul b c, Bialgebra.counit_one⟩

/-- The product of `B ⊗ B` is `(m ⊗ m) ∘ (1 ⊗ τ ⊗ 1)`, with `τ` the exchange of factors. -/
theorem mul_eq_map_mul' (x y : B ⊗[A] B) :
    x * y = TensorProduct.map (LinearMap.mul' A B) (LinearMap.mul' A B)
      (TensorProduct.tensorTensorTensorComm A B B B B (x ⊗ₜ[A] y)) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x₁ x₂ h₁ h₂ => rw [add_mul, h₁, h₂, TensorProduct.add_tmul, map_add, map_add]
  | tmul a b =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add y₁ y₂ h₁ h₂ => rw [mul_add, h₁, h₂, TensorProduct.tmul_add, map_add, map_add]
    | tmul c d => simp

/-- Condition (iv): the multiplication is a morphism of coalgebras from `B ⊗ B`, whose
comultiplication is `(1 ⊗ τ ⊗ 1) ∘ (μ ⊗ μ)` and whose counit is `ε ⊗ ε`. -/
theorem comul_mul'_tmul (b c : B) :
    comul (R := A) (LinearMap.mul' A B (b ⊗ₜ[A] c)) =
        TensorProduct.map (LinearMap.mul' A B) (LinearMap.mul' A B)
          (TensorProduct.tensorTensorTensorComm A B B B B (comul b ⊗ₜ[A] comul c)) ∧
      counit (R := A) (LinearMap.mul' A B (b ⊗ₜ[A] c)) = counit b * counit c := by
  rw [LinearMap.mul'_apply, Bialgebra.comul_mul, Bialgebra.counit_mul, mul_eq_map_mul']
  exact ⟨rfl, rfl⟩

/-- Condition (iv): the unit map is a morphism of coalgebras from `A`, whose comultiplication
is `a ↦ a ⊗ 1` and whose counit is the identity. -/
theorem comul_counit_algebraMap (a : A) :
    comul (R := A) (algebraMap A B a) = algebraMap A B a ⊗ₜ[A] (1 : B) ∧
      counit (R := A) (algebraMap A B a) = a :=
  ⟨by rw [Bialgebra.comul_algebraMap, Algebra.TensorProduct.algebraMap_apply],
    Bialgebra.counit_algebraMap a⟩

/-- Over a non-zero ring a bialgebra is not the zero ring: its counit sends `1` to `1`. -/
theorem nontrivial [Nontrivial A] : Nontrivial B := by
  refine ⟨⟨0, 1, fun h => ?_⟩⟩
  have h1 : counit (R := A) (1 : B) = 1 := Bialgebra.counit_one
  rw [← h, map_zero] at h1
  exact zero_ne_one h1

end Laws

section Construction

variable {A B : Type*} [CommRing A] [Ring B] [Algebra A B]

/-- The structure from the data of the definition: an algebra `B` over a commutative ring with
algebra maps `μ : B → B ⊗ B` and `ε : B → A` that satisfy the coalgebra laws. -/
@[instance_reducible]
def ofAlgHom (μ : B →ₐ[A] B ⊗[A] B) (ε : B →ₐ[A] A)
    (hμ : ∀ b, TensorProduct.assoc A B B B (μ.toLinearMap.rTensor B (μ b)) =
      μ.toLinearMap.lTensor B (μ b))
    (hl : ∀ b, ε.toLinearMap.rTensor B (μ b) = 1 ⊗ₜ[A] b)
    (hr : ∀ b, ε.toLinearMap.lTensor B (μ b) = b ⊗ₜ[A] 1) : BialgebraOver A B :=
  @Bialgebra.mk' A B _ _ _
    { comul := μ.toLinearMap
      counit := ε.toLinearMap
      coassoc := LinearMap.ext hμ
      rTensor_counit_comp_comul := LinearMap.ext hl
      lTensor_counit_comp_comul := LinearMap.ext hr }
    (map_one ε) (map_mul ε _ _) (map_one μ) (map_mul μ _ _)

/-- The bialgebra built from algebra maps `μ` and `ε` has the given algebra structure, the
comultiplication `μ` and the counit `ε`. -/
theorem ofAlgHom_comul_counit (μ : B →ₐ[A] B ⊗[A] B) (ε : B →ₐ[A] A)
    (hμ : ∀ b, TensorProduct.assoc A B B B (μ.toLinearMap.rTensor B (μ b)) =
      μ.toLinearMap.lTensor B (μ b))
    (hl : ∀ b, ε.toLinearMap.rTensor B (μ b) = 1 ⊗ₜ[A] b)
    (hr : ∀ b, ε.toLinearMap.lTensor B (μ b) = b ⊗ₜ[A] 1) :
    (ofAlgHom μ ε hμ hl hr).toAlgebra = ‹Algebra A B› ∧
      (ofAlgHom μ ε hμ hl hr).comul = μ.toLinearMap ∧
        (ofAlgHom μ ε hμ hl hr).counit = ε.toLinearMap :=
  ⟨rfl, rfl, rfl⟩

end Construction

section Examples

variable (A : Type*) [CommSemiring A]

/-- The ground ring, a bialgebra over itself. -/
@[instance_reducible]
def self : BialgebraOver A A :=
  CommSemiring.toBialgebra A

/-- On the ground ring the comultiplication is `a ↦ 1 ⊗ a` and the counit is the identity. -/
theorem self_comul_counit (a : A) :
    (self A).comul a = (1 : A) ⊗ₜ[A] a ∧ (self A).counit a = a :=
  ⟨rfl, rfl⟩

variable (M : Type*) [Monoid M]

/-- The monoid algebra `A[M]`, a bialgebra over `A`. -/
@[instance_reducible]
noncomputable def monoidAlgebra : BialgebraOver A (MonoidAlgebra A M) :=
  MonoidAlgebra.instBialgebra A A M

/-- In the monoid algebra the elements of the monoid are group-like, `μ(g) = g ⊗ g`, and the
counit is the sum of the coefficients. -/
theorem monoidAlgebra_comul_counit_single (g : M) (a : A) :
    (monoidAlgebra A M).comul (MonoidAlgebra.single g a) =
        MonoidAlgebra.single g 1 ⊗ₜ[A] MonoidAlgebra.single g a ∧
      (monoidAlgebra A M).counit (MonoidAlgebra.single g a) = a := by
  constructor
  · change Coalgebra.comul (R := A) (MonoidAlgebra.single g a) = _
    simp
  · change Coalgebra.counit (R := A) (MonoidAlgebra.single g a) = _
    simp

/-- A value in `ℤ[ℕ]`, the polynomials in `x = single 1 1` with `ℕ` written multiplicatively: the
comultiplication of `1 + 2x` is `1 ⊗ 1 + 2 (x ⊗ x)`, and its counit is `3`. -/
theorem monoidAlgebra_comul_one_add (x : MonoidAlgebra ℤ (Multiplicative ℕ))
    (hx : x = MonoidAlgebra.single (Multiplicative.ofAdd 1) 1) :
    (monoidAlgebra ℤ (Multiplicative ℕ)).comul (1 + (2 : ℤ) • x) =
        1 ⊗ₜ[ℤ] 1 + (2 : ℤ) • (x ⊗ₜ[ℤ] x) ∧
      (monoidAlgebra ℤ (Multiplicative ℕ)).counit (1 + (2 : ℤ) • x) = 3 := by
  subst hx
  have h1 := monoidAlgebra_comul_counit_single ℤ (Multiplicative ℕ) 1 1
  have hx := monoidAlgebra_comul_counit_single ℤ (Multiplicative ℕ) (Multiplicative.ofAdd 1) 1
  rw [map_add, map_smul, map_add, map_smul, MonoidAlgebra.one_def, h1.1, h1.2, hx.1, hx.2]
  exact ⟨rfl, rfl⟩

end Examples

section NonExamples

open Matrix

/-- The ring of `2 × 2` matrices over `ℚ` carries no bialgebra structure over `ℚ`: a counit would
be a ring map to `ℚ`, which takes the same value `x` with `x² = 0` and `2x = 1` on both diagonal
matrix units. -/
theorem isEmpty_matrix : IsEmpty (BialgebraOver ℚ (Matrix (Fin 2) (Fin 2) ℚ)) := by
  refine ⟨fun h => ?_⟩
  have hmul : ∀ x y, h.counit (x * y) = h.counit x * h.counit y :=
    fun x y => @Bialgebra.counit_mul ℚ _ _ _ h x y
  have hone : h.counit 1 = 1 := @Bialgebra.counit_one ℚ _ _ _ h
  have h00 : h.counit (single 0 0 1) = h.counit (single 0 1 1) * h.counit (single 1 0 1) := by
    rw [← hmul]; simp
  have h11 : h.counit (single 1 1 1) = h.counit (single 1 0 1) * h.counit (single 0 1 1) := by
    rw [← hmul]; simp
  have hz : h.counit (single 0 0 1) * h.counit (single 1 1 1) = 0 := by
    rw [← hmul]; simp
  have hsum : h.counit (single 0 0 1) + h.counit (single 1 1 1) = 1 := by
    rw [← map_add, ← hone]
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have heq : h.counit (single 0 0 1) = h.counit (single 1 1 1) := by rw [h00, h11, mul_comm]
  rw [heq] at hz hsum
  have h0 : h.counit (single (1 : Fin 2) (1 : Fin 2) (1 : ℚ)) = 0 := by simpa using hz
  rw [h0] at hsum
  norm_num at hsum

end NonExamples

end BialgebraOver
