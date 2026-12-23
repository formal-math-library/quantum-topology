import Canon.ClassicalLanglands.Representation.Regular
import Canon.Lemmas.Links3.Comodule.Character
import Canon.Published3.Comodule.Character

/-!
# Matrix coefficients and characters of comodules, tested

* The coefficients in a basis are the entries of the matrix of the comodule; for the vector comodule
  of `O_q(SL_n)` they are the generators `x i j`, and the character is `∑ x i i`.
* The character is the sum of the diagonal coefficients in every basis.  A linear form on the
  coalgebra takes on it the trace of its action on the comodule; the counit takes the dimension.
* Isomorphic comodules have the same character, and the character of a tensor product is the product
  of the characters.
* Over a commutative Hopf algebra the coefficients are those of the representation of the group.
-/

namespace Published3.ComoduleCharacterTest

open CategoryTheory TensorProduct

universe u v

section Coalgebra

variable {k : Type u} {A : Type v} [Field k] [AddCommGroup A] [Module k A] [Coalgebra k A]
  (M : FDComod k A)

/-- The counit of the coefficient of `φ` and `v` is the value `φ v`. -/
theorem counit_coefficient (φ : Module.Dual k M) (v : M) :
    Coalgebra.counit (R := k) (comoduleCoefficient M φ v) = φ v :=
  FDComod.counit_coeffMap M φ v

/-- In a basis `b` with coefficients `c i j` the coaction is `b j ↦ ∑ i, b i ⊗ c i j`. -/
theorem coact_basis {ι : Type*} [Fintype ι] (b : Module.Basis ι k M) (j : ι) :
    M.coact (b j) = ∑ i, b i ⊗ₜ[k] comoduleCoefficient M (b.coord i) (b j) := by
  have h (t : M ⊗[k] A) : t = ∑ i, b i ⊗ₜ[k] TensorProduct.lid k A ((b.coord i).rTensor A t) := by
    induction t with
    | zero => simp
    | tmul m a =>
      simp_rw [LinearMap.rTensor_tmul, TensorProduct.lid_tmul, TensorProduct.tmul_smul,
        TensorProduct.smul_tmul', ← TensorProduct.sum_tmul, Module.Basis.coord_apply, b.sum_repr]
    | add s t hs ht =>
      simp_rw [map_add, TensorProduct.tmul_add, Finset.sum_add_distrib, ← hs, ← ht]
  exact h _

/-- A linear form on the coalgebra takes on the sum of the diagonal coefficients in a basis the
trace of its action. -/
theorem apply_sum {ι : Type*} [Fintype ι] (b : Module.Basis ι k M) (ψ : A →ₗ[k] k) :
    ψ (∑ i, comoduleCoefficient M (b.coord i) (b i)) =
      LinearMap.trace k M (FDComod.act ψ M) :=
  apply_sum_comoduleCoefficient M b ψ

/-- A linear form on the coalgebra takes on the character the trace of its action. -/
theorem apply_character (ψ : A →ₗ[k] k) :
    ψ (comoduleCharacter M) = LinearMap.trace k M (FDComod.act ψ M) :=
  apply_comoduleCharacter M ψ

/-- The character is the sum of the diagonal coefficients in any basis. -/
theorem character_eq_sum {ι : Type*} [Fintype ι] (b : Module.Basis ι k M) :
    comoduleCharacter M = ∑ i, comoduleCoefficient M (b.coord i) (b i) :=
  comoduleCharacter_eq_sum M b

/-- The counit of the character is the dimension. -/
theorem counit_character :
    Coalgebra.counit (R := k) (comoduleCharacter M) = (Module.finrank k M : k) := by
  rw [apply_character, FDComod.act_counit, LinearMap.trace_id]

/-- Isomorphic comodules have the same character. -/
theorem character_congr {M N : FDComod k A} (e : M ≅ N) :
    comoduleCharacter M = comoduleCharacter N :=
  comoduleCharacter_congr e

end Coalgebra

section Bialgebra

variable {k : Type u} {A : Type v} [Field k] [Ring A] [Bialgebra k A] (M N : FDComod k A)

/-- The coefficient of a tensor product of forms and vectors is the product of the coefficients. -/
theorem coefficient_tensor (φ : Module.Dual k M) (ψ : Module.Dual k N) (v : M) (w : N) :
    comoduleCoefficient (FDComod.tensorObj M N)
        (TensorProduct.lid k k ∘ₗ TensorProduct.map φ ψ) (v ⊗ₜ[k] w) =
      comoduleCoefficient M φ v * comoduleCoefficient N ψ w :=
  comoduleCoefficient_tensor M N φ ψ v w

/-- The character of a tensor product is the product of the characters. -/
theorem character_tensor :
    comoduleCharacter (FDComod.tensorObj M N) = comoduleCharacter M * comoduleCharacter N :=
  comoduleCharacter_tensor M N

end Bialgebra

/-- The coefficients of the vector comodule of `O_q(SL_n)` are its generators. -/
theorem coefficient_vectorComodule {k : Type u} [Field k] (q : kˣ) (n : ℕ) (i j : Fin n) :
    comoduleCoefficient (_root_.QuantumGroup.OqSL.vectorComodule q n) (LinearMap.proj i)
      (Pi.single j 1 : Fin n → k) = _root_.QuantumGroup.OqSL.x i j :=
  comoduleCoefficient_vectorComodule q n i j

/-- The character of the vector comodule of `O_q(SL_n)` is the sum of the diagonal generators. -/
theorem character_vectorComodule {k : Type u} [Field k] (q : kˣ) (n : ℕ) :
    comoduleCharacter (_root_.QuantumGroup.OqSL.vectorComodule q n) =
      ∑ i, _root_.QuantumGroup.OqSL.x i i :=
  comoduleCharacter_vectorComodule q n

/-- Over a commutative Hopf algebra the coefficients are the matrix coefficients of the
representation of the affine group. -/
theorem coefficient_eq_matrixCoefficient {k : Type u} [Field k] {H : Type v} [CommRing H]
    [HopfAlgebra k H] (M : FDComod k H) (φ : Module.Dual k M) (v : M) :
    comoduleCoefficient M φ v = FDComod.matrixCoefficient M (φ ⊗ₜ v) :=
  (FDComod.matrixCoefficient_tmul M φ v).symm

end Published3.ComoduleCharacterTest
