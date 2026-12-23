/-
Tests for the two monoidal structures on the category of commutative Frobenius algebras over a
field: the tensor product and the direct sum.
-/
import Canon.RingTheory.Frobenius.Basic
import Mathlib.Algebra.Algebra.Prod
import Mathlib.CategoryTheory.Monoidal.Category
import Mathlib.RingTheory.TensorProduct.Basic
import Canon.RingTheory.Frobenius.Monoidal
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.RingTheory.TensorProduct.Pi

/-!
# Tests for the monoidal structures on the category of Frobenius algebras

* values of the forms, of the unit objects and of the structure isomorphisms of both structures,
  and the dimensions of the products;
* the two structures differ: the units are not isomorphic, neither unit is a unit for the other
  product, and the tensor product distributes over the direct sum;
* the form of the unit matters: the field with a rescaled form is not a unit for the tensor
  product;
* the pair `CommFrobeniusAlgebra.monoidalCategories`: which structure comes first;
* the link with the direct sum of a family `CommFrobeniusAlgebra.pi` and with the bundle
  `CommFrobeniusAlgebra.MonoidalStructures`.
-/

namespace CommFrobeniusAlgebra.MonoidalSanity

universe u

open CategoryTheory MonoidalCategory

open scoped TensorProduct

variable {K : Type u} [Field K]

/-! ### The tensor product -/

section Tensor

attribute [local instance] monoidalCategories.tensor

/-- The form of the tensor product is `a ⊗ b ↦ f a * g b`. -/
theorem tensorObj_form_tmul (A B : CommFrobeniusAlgebra.{u, u} K) (a : A) (b : B) :
    (A ⊗ B).form (a ⊗ₜ[K] b) = A.form a * B.form b :=
  rfl

/-- The unit of the tensor product is the field with the identity as its form. -/
theorem tensorUnit_form (k : K) : (𝟙_ (CommFrobeniusAlgebra.{u, u} K)).form k = k :=
  rfl

/-- The unit of the tensor product has dimension one. -/
theorem finrank_tensorUnit : Module.finrank K (𝟙_ (CommFrobeniusAlgebra.{u, u} K)) = 1 :=
  Module.finrank_self K

/-- Over the rational numbers: the unit of the tensor product has dimension one. -/
theorem finrank_tensorUnit_rat : Module.finrank ℚ (𝟙_ (CommFrobeniusAlgebra.{0, 0} ℚ)) = 1 :=
  Module.finrank_self ℚ

/-- Over the rational numbers: the form of the unit of the tensor product, and the form of the
tensor square of the unit, take the value `1` at the unit element. -/
theorem tensorUnit_form_one_rat :
    (𝟙_ (CommFrobeniusAlgebra.{0, 0} ℚ)).form 1 = 1 ∧
      (𝟙_ (CommFrobeniusAlgebra.{0, 0} ℚ) ⊗ 𝟙_ (CommFrobeniusAlgebra.{0, 0} ℚ)).form 1 = 1 :=
  ⟨rfl, mul_one (1 : ℚ)⟩

/-- The dimension of the tensor product is the product of the dimensions. -/
theorem finrank_tensorObj (A B : CommFrobeniusAlgebra.{u, u} K) :
    Module.finrank K (A ⊗ B : CommFrobeniusAlgebra.{u, u} K) =
      Module.finrank K A * Module.finrank K B :=
  Module.finrank_tensorProduct

/-- The tensor product of two morphisms acts factorwise. -/
theorem tensorHom_tmul {A A' B B' : CommFrobeniusAlgebra.{u, u} K} (φ : A ⟶ A') (ψ : B ⟶ B')
    (a : A) (b : B) :
    (φ ⊗ₘ ψ).toAlgEquiv (a ⊗ₜ[K] b) = φ.toAlgEquiv a ⊗ₜ[K] ψ.toAlgEquiv b :=
  rfl

/-- The associativity isomorphism moves the brackets. -/
theorem associator_hom_tmul (A B C : CommFrobeniusAlgebra.{u, u} K) (a : A) (b : B) (c : C) :
    (α_ A B C).hom.toAlgEquiv ((a ⊗ₜ[K] b) ⊗ₜ[K] c) = a ⊗ₜ[K] (b ⊗ₜ[K] c) :=
  rfl

/-- The left unit isomorphism is the scalar multiplication. -/
theorem leftUnitor_hom_tmul (A : CommFrobeniusAlgebra.{u, u} K) (k : K) (a : A) :
    (λ_ A).hom.toAlgEquiv (k ⊗ₜ[K] a) = k • a :=
  rfl

/-- The right unit isomorphism is the scalar multiplication. -/
theorem rightUnitor_hom_tmul (A : CommFrobeniusAlgebra.{u, u} K) (a : A) (k : K) :
    (ρ_ A).hom.toAlgEquiv (a ⊗ₜ[K] k) = k • a :=
  rfl

/-- The tensor product is commutative up to an isomorphism of Frobenius algebras, which swaps
the factors. -/
theorem exists_hom_tensorObj_comm (A B : CommFrobeniusAlgebra.{u, u} K) :
    ∃ φ : (A ⊗ B : CommFrobeniusAlgebra.{u, u} K) ⟶ B ⊗ A,
      ∀ (a : A) (b : B), φ.toAlgEquiv (a ⊗ₜ[K] b) = b ⊗ₜ[K] a := by
  refine ⟨⟨Algebra.TensorProduct.comm K A B, fun x => ?_⟩, fun a b => rfl⟩
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => exact mul_comm _ _
  | add x y hx hy => simp only [map_add, hx, hy]

end Tensor

/-! ### The direct sum -/

section Sum

attribute [local instance] monoidalCategories.sum

/-- The form of the direct sum is `(a, b) ↦ f a + g b`. -/
theorem sumObj_form_apply (A B : CommFrobeniusAlgebra.{u, u} K) (a : A) (b : B) :
    (A ⊗ B).form (a, b) = A.form a + B.form b :=
  rfl

/-- The operations of the direct sum are componentwise, and its unit is `(1, 1)`. -/
theorem sumObj_mul_apply (A B : CommFrobeniusAlgebra.{u, u} K) (a a' : A) (b b' : B) :
    ((a, b) * (a', b') : (A ⊗ B : CommFrobeniusAlgebra.{u, u} K)) = (a * a', b * b') ∧
      (1 : (A ⊗ B : CommFrobeniusAlgebra.{u, u} K)) = (1, 1) :=
  ⟨rfl, rfl⟩

/-- The unit of the direct sum is the zero algebra. -/
theorem subsingleton_sumUnit : Subsingleton (𝟙_ (CommFrobeniusAlgebra.{u, u} K)) :=
  inferInstanceAs (Subsingleton PUnit)

/-- The unit of the direct sum has dimension zero. -/
theorem finrank_sumUnit : Module.finrank K (𝟙_ (CommFrobeniusAlgebra.{u, u} K)) = 0 := by
  have := subsingleton_sumUnit (K := K)
  exact Module.finrank_zero_of_subsingleton

/-- Over the rational numbers: the unit of the direct sum has dimension zero. -/
theorem finrank_sumUnit_rat : Module.finrank ℚ (𝟙_ (CommFrobeniusAlgebra.{0, 0} ℚ)) = 0 :=
  finrank_sumUnit

/-- Over the rational numbers: the form of the unit of the direct sum vanishes at the unit
element. -/
theorem sumUnit_form_one_rat : (𝟙_ (CommFrobeniusAlgebra.{0, 0} ℚ)).form 1 = 0 :=
  rfl

/-- The dimension of the direct sum is the sum of the dimensions. -/
theorem finrank_sumObj (A B : CommFrobeniusAlgebra.{u, u} K) :
    Module.finrank K (A ⊗ B : CommFrobeniusAlgebra.{u, u} K) =
      Module.finrank K A + Module.finrank K B := by
  have := A.isFrobeniusForm.finite
  have := B.isFrobeniusForm.finite
  exact Module.finrank_prod

/-- The direct sum of two morphisms acts componentwise. -/
theorem sumHom_apply {A A' B B' : CommFrobeniusAlgebra.{u, u} K} (φ : A ⟶ A') (ψ : B ⟶ B')
    (a : A) (b : B) : (φ ⊗ₘ ψ).toAlgEquiv (a, b) = (φ.toAlgEquiv a, ψ.toAlgEquiv b) :=
  rfl

/-- The associativity isomorphism moves the brackets. -/
theorem sumAssociator_hom_apply (A B C : CommFrobeniusAlgebra.{u, u} K) (a : A) (b : B) (c : C) :
    (α_ A B C).hom.toAlgEquiv ((a, b), c) = (a, (b, c)) :=
  rfl

/-- The unit isomorphisms drop the component in the zero algebra. -/
theorem sumUnitor_hom_apply (A : CommFrobeniusAlgebra.{u, u} K) (a : A)
    (z : (𝟙_ (CommFrobeniusAlgebra.{u, u} K))) :
    (λ_ A).hom.toAlgEquiv (z, a) = a ∧ (ρ_ A).hom.toAlgEquiv (a, z) = a :=
  ⟨rfl, rfl⟩

/-- The direct sum is commutative up to an isomorphism of Frobenius algebras, which swaps the
components. -/
theorem exists_hom_sumObj_comm (A B : CommFrobeniusAlgebra.{u, u} K) :
    ∃ φ : (A ⊗ B : CommFrobeniusAlgebra.{u, u} K) ⟶ B ⊗ A,
      ∀ (a : A) (b : B), φ.toAlgEquiv (a, b) = (b, a) :=
  ⟨⟨AlgEquiv.ofLinearEquiv (LinearEquiv.prodComm K A B) rfl fun _ _ => rfl, fun x =>
    add_comm (B.form x.2) (A.form x.1)⟩, fun _ _ => rfl⟩

end Sum

/-! ### The two structures compared -/

/-- The units of the two structures are not isomorphic: the field has dimension one and the zero
algebra dimension zero. -/
theorem isEmpty_hom_tensorUnit_snd_fst :
    IsEmpty ((monoidalCategories K).2.tensorUnit ⟶ (monoidalCategories K).1.tensorUnit) :=
  show IsEmpty (ground K ⟶ zero K) from
  ⟨fun φ => one_ne_zero (α := K) (by
    have h := φ.toAlgEquiv.symm_apply_apply (1 : K)
    rw [Subsingleton.elim (φ.toAlgEquiv 1) 0, map_zero] at h
    exact h.symm)⟩

/-- The unit of the tensor product is not a unit for the direct sum: `K ⊕ A` has one dimension
more than `A`. -/
theorem isEmpty_hom_fst_tensorObj_snd_tensorUnit (A : CommFrobeniusAlgebra.{u, u} K) :
    IsEmpty ((monoidalCategories K).1.tensorObj (monoidalCategories K).2.tensorUnit A ⟶ A) :=
  show IsEmpty ((ground K).sum A ⟶ A) from
  ⟨fun φ => by
    have := A.isFrobeniusForm.finite
    have h := φ.toAlgEquiv.toLinearEquiv.finrank_eq
    rw [show Module.finrank K ((ground K).sum A) = Module.finrank K K + Module.finrank K A from
      Module.finrank_prod, Module.finrank_self] at h
    omega⟩

/-- The unit of the direct sum is not a unit for the tensor product: `0 ⊗ A` is zero. -/
theorem isEmpty_hom_snd_tensorObj_fst_tensorUnit (A : CommFrobeniusAlgebra.{u, u} K)
    [Nontrivial A] :
    IsEmpty ((monoidalCategories K).2.tensorObj (monoidalCategories K).1.tensorUnit A ⟶ A) :=
  show IsEmpty ((zero K).tensor A ⟶ A) from
  ⟨fun φ => by
    have h0 : ∀ x : (zero K).tensor A, x = 0 := fun x => by
      induction x using TensorProduct.induction_on with
      | zero => rfl
      | tmul z a => rw [Subsingleton.elim z 0, TensorProduct.zero_tmul]
      | add x y hx hy => rw [hx, hy, add_zero]
    have h := φ.toAlgEquiv.apply_symm_apply (1 : A)
    rw [h0 (φ.toAlgEquiv.symm 1), map_zero] at h
    exact zero_ne_one h⟩

/-- The tensor product distributes over the direct sum, up to an isomorphism of Frobenius
algebras. -/
theorem exists_hom_tensorObj_snd_tensorObj_fst (A B C : CommFrobeniusAlgebra.{u, u} K) :
    ∃ φ : (monoidalCategories K).2.tensorObj A ((monoidalCategories K).1.tensorObj B C) ⟶
        (monoidalCategories K).1.tensorObj ((monoidalCategories K).2.tensorObj A B)
          ((monoidalCategories K).2.tensorObj A C),
      ∀ (a : A) (b : B) (c : C), φ.toAlgEquiv (a ⊗ₜ[K] (b, c)) = (a ⊗ₜ[K] b, a ⊗ₜ[K] c) := by
  show ∃ φ : A.tensor (B.sum C) ⟶ (A.tensor B).sum (A.tensor C),
    ∀ (a : A) (b : B) (c : C), φ.toAlgEquiv (a ⊗ₜ[K] (b, c)) = (a ⊗ₜ[K] b, a ⊗ₜ[K] c)
  refine ⟨⟨Algebra.TensorProduct.prodRight K K A B C, fun x => ?_⟩, fun a b c => rfl⟩
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a x => exact (mul_add (A.form a) (B.form x.1) (C.form x.2)).symm
  | add x y hx hy => simp only [map_add, hx, hy]

/-! ### Values over the rational numbers -/

/-- In the tensor square of `ℚ × ℚ` with the form `(a, b) ↦ a + b`, the form takes the value
`3 * 7 = 21` at `(1, 2) ⊗ (3, 4)`. -/
theorem form_tensor_sum_ground :
    ((monoidalCategories ℚ).2.tensorObj
      ((monoidalCategories ℚ).1.tensorObj (ground ℚ) (ground ℚ))
      ((monoidalCategories ℚ).1.tensorObj (ground ℚ) (ground ℚ))).form
      (((1 : ℚ), (2 : ℚ)) ⊗ₜ[ℚ] ((3 : ℚ), (4 : ℚ))) = 21 := by
  show ((1 : ℚ) + 2) * (3 + 4) = 21
  norm_num

/-- In the direct sum of two copies of `ℚ × ℚ` with the form `(a, b) ↦ a + b`, the form takes the
value `10` at `((1, 2), (3, 4))`. -/
theorem form_sum_sum_ground :
    ((monoidalCategories ℚ).1.tensorObj
      ((monoidalCategories ℚ).1.tensorObj (ground ℚ) (ground ℚ))
      ((monoidalCategories ℚ).1.tensorObj (ground ℚ) (ground ℚ))).form
      (((1 : ℚ), (2 : ℚ)), ((3 : ℚ), (4 : ℚ))) = 10 := by
  show ((1 : ℚ) + 2) + (3 + 4) = 10
  norm_num

/-- The direct sum keeps the order of its summands: in the sum of `ℚ` and `ℚ × ℚ`, the element
with the components `1` and `0` is `(1, (0, 0))`, at which the form takes the value `1`. -/
theorem form_sum_ground_sum_one_zero :
    ((monoidalCategories ℚ).1.tensorObj (ground ℚ)
      ((monoidalCategories ℚ).1.tensorObj (ground ℚ) (ground ℚ))).form (1, 0) = 1 := by
  show (1 : ℚ) + ((0 : ℚ) + 0) = 1
  norm_num

/-- Both products of `ℚ × ℚ` with itself have dimension four. -/
theorem finrank_tensor_sum_ground :
    Module.finrank ℚ ((monoidalCategories ℚ).2.tensorObj
        ((monoidalCategories ℚ).1.tensorObj (ground ℚ) (ground ℚ))
        ((monoidalCategories ℚ).1.tensorObj (ground ℚ) (ground ℚ))) = 4 ∧
      Module.finrank ℚ ((monoidalCategories ℚ).1.tensorObj
        ((monoidalCategories ℚ).1.tensorObj (ground ℚ) (ground ℚ))
        ((monoidalCategories ℚ).1.tensorObj (ground ℚ) (ground ℚ))) = 4 := by
  show Module.finrank ℚ (((ground ℚ).sum (ground ℚ)).tensor ((ground ℚ).sum (ground ℚ))) = 4 ∧
    Module.finrank ℚ (((ground ℚ).sum (ground ℚ)).sum ((ground ℚ).sum (ground ℚ))) = 4
  have h2 : Module.finrank ℚ ((ground ℚ).sum (ground ℚ)) = 2 := by
    rw [show Module.finrank ℚ ((ground ℚ).sum (ground ℚ)) =
      Module.finrank ℚ ℚ + Module.finrank ℚ ℚ from Module.finrank_prod, Module.finrank_self]
  refine ⟨?_, ?_⟩
  · rw [show Module.finrank ℚ (((ground ℚ).sum (ground ℚ)).tensor ((ground ℚ).sum (ground ℚ))) =
      Module.finrank ℚ ((ground ℚ).sum (ground ℚ)) * Module.finrank ℚ ((ground ℚ).sum (ground ℚ))
      from Module.finrank_tensorProduct, h2]
  · rw [show Module.finrank ℚ (((ground ℚ).sum (ground ℚ)).sum ((ground ℚ).sum (ground ℚ))) =
      Module.finrank ℚ ((ground ℚ).sum (ground ℚ)) + Module.finrank ℚ ((ground ℚ).sum (ground ℚ))
      from Module.finrank_prod, h2]

/-! ### The form of the unit matters -/

/-- The field `K` with the form `k ↦ c * k`, for a nonzero scalar `c`. -/
noncomputable def scaled (c : K) (hc : c ≠ 0) : CommFrobeniusAlgebra.{u, u} K where
  carrier := K
  form := c • LinearMap.id
  isFrobeniusForm := LinearMap.IsFrobeniusForm.of_forall_form_mul_eq_zero fun a ha => by
    have h : c * (a * 1) = 0 := ha 1
    rw [mul_one] at h
    exact (mul_eq_zero.1 h).resolve_left hc

/-- The field with the form `k ↦ c * k`, `c ≠ 1`, is not a unit for the tensor product: its
product with the unit `K` is not isomorphic to `K`, the forms taking the values `c` and `1` at the
unit elements. -/
theorem isEmpty_hom_scaled_tensor_ground (c : K) (hc : c ≠ 0) (hc1 : c ≠ 1) :
    IsEmpty ((monoidalCategories K).2.tensorObj (scaled c hc) (monoidalCategories K).2.tensorUnit ⟶
      (monoidalCategories K).2.tensorUnit) :=
  show IsEmpty ((scaled c hc).tensor (ground K) ⟶ ground K) from
  ⟨fun φ => hc1 (by
    have h := φ.form_apply (1 : (scaled c hc).tensor (ground K))
    rw [map_one] at h
    have h1 : ((scaled c hc).tensor (ground K)).form 1 = c * 1 * 1 := rfl
    rw [h1, mul_one, mul_one] at h
    exact h.symm)⟩

/-! ### The direct sum of a family -/

/-- The binary direct sum is the direct sum `CommFrobeniusAlgebra.pi` of the family of its two
summands, up to an isomorphism of Frobenius algebras which sends `(a, b)` to the family with the
members `a` and `b`. -/
theorem exists_hom_sum_pi (A B : CommFrobeniusAlgebra.{u, u} K) :
    ∃ φ : (monoidalCategories K).1.tensorObj A B ⟶ pi fun i : ULift.{u} Bool => cond i.down A B,
      ∀ (a : A) (b : B), φ.toAlgEquiv (a, b) ⟨true⟩ = a ∧ φ.toAlgEquiv (a, b) ⟨false⟩ = b := by
  show ∃ φ : A.sum B ⟶ pi fun i : ULift.{u} Bool => cond i.down A B,
    ∀ (a : A) (b : B), φ.toAlgEquiv (a, b) ⟨true⟩ = a ∧ φ.toAlgEquiv (a, b) ⟨false⟩ = b
  let e : (A × B) ≃ₐ[K] ∀ i : ULift.{u} Bool, (cond i.down A B : CommFrobeniusAlgebra.{u, u} K) :=
    { toFun := fun x i => match i with
        | ⟨true⟩ => x.1
        | ⟨false⟩ => x.2
      invFun := fun f => (f ⟨true⟩, f ⟨false⟩)
      left_inv := fun _ => rfl
      right_inv := fun f => by
        funext i
        rcases i with ⟨_ | _⟩ <;> rfl
      map_mul' := fun x y => by
        funext i
        rcases i with ⟨_ | _⟩ <;> rfl
      map_add' := fun x y => by
        funext i
        rcases i with ⟨_ | _⟩ <;> rfl
      commutes' := fun r => by
        funext i
        rcases i with ⟨_ | _⟩ <;> rfl }
  refine ⟨⟨e, fun x => ?_⟩, fun a b => ⟨rfl, rfl⟩⟩
  have hu : (Finset.univ : Finset (ULift.{u} Bool)) = {⟨true⟩, ⟨false⟩} := by
    ext i
    rcases i with ⟨_ | _⟩ <;> simp
  show (LinearMap.lsum K (fun i : ULift.{u} Bool => (cond i.down A B :
    CommFrobeniusAlgebra.{u, u} K)) K fun i => (cond i.down A B :
    CommFrobeniusAlgebra.{u, u} K).form) (e x) = A.form x.1 + B.form x.2
  rw [LinearMap.lsum_apply, LinearMap.sum_apply, hu, Finset.sum_pair (by simp)]
  rfl

/-! ### The pair of the two structures -/

/-- Over the rational numbers, the unit of the first structure of the pair has dimension zero:
the first structure is the direct sum. -/
theorem finrank_tensorUnit_fst_monoidalCategories_rat :
    Module.finrank ℚ ((monoidalCategories ℚ).1.tensorUnit : CommFrobeniusAlgebra.{0, 0} ℚ) = 0 :=
  finrank_sumUnit_rat

/-- Over the rational numbers, the unit of the second structure of the pair has dimension one:
the second structure is the tensor product. -/
theorem finrank_tensorUnit_snd_monoidalCategories_rat :
    Module.finrank ℚ ((monoidalCategories ℚ).2.tensorUnit : CommFrobeniusAlgebra.{0, 0} ℚ) = 1 :=
  finrank_tensorUnit_rat

/-- Over the rational numbers, the first product of `ℚ` with itself is `ℚ × ℚ` with the form
`(a, b) ↦ a + b`, which takes the value `5` at `(2, 3)`. -/
theorem form_tensorObj_fst_monoidalCategories_rat :
    ((monoidalCategories ℚ).1.tensorObj (ground ℚ) (ground ℚ)).form ((2 : ℚ), (3 : ℚ)) = 5 := by
  show (2 : ℚ) + 3 = 5
  norm_num

/-- Over the rational numbers, the second product of `ℚ` with itself is `ℚ ⊗ ℚ` with the form
`a ⊗ b ↦ a * b`, which takes the value `6` at `2 ⊗ 3`. -/
theorem form_tensorObj_snd_monoidalCategories_rat :
    ((monoidalCategories ℚ).2.tensorObj (ground ℚ) (ground ℚ)).form ((2 : ℚ) ⊗ₜ[ℚ] (3 : ℚ)) = 6 := by
  show (2 : ℚ) * 3 = 6
  norm_num

/-- The products of the two structures of the pair have the dimensions `m + n` and `m * n`. -/
theorem finrank_tensorObj_monoidalCategories (A B : CommFrobeniusAlgebra.{u, u} K) :
    Module.finrank K ((monoidalCategories K).1.tensorObj A B) =
        Module.finrank K A + Module.finrank K B ∧
      Module.finrank K ((monoidalCategories K).2.tensorObj A B) =
        Module.finrank K A * Module.finrank K B :=
  ⟨finrank_sumObj A B, finrank_tensorObj A B⟩

end CommFrobeniusAlgebra.MonoidalSanity
