/-
The two monoidal structures on the category of commutative Frobenius algebras over a field: the
tensor product, with unit the field, and the direct sum, with unit the zero algebra.
-/
import Canon.Lemmas.Frobenius.FormTensor
import Mathlib.Algebra.Ring.PUnit
import Mathlib.CategoryTheory.Monoidal.Category

/-!
# Monoidal structures on the category of Frobenius algebras

The objects of the category `CommFrobeniusAlgebra K` are the commutative finite-dimensional
algebras over the field `K` with a Frobenius form, and its morphisms are the isomorphisms of
algebras that preserve the forms.  Two operations on the objects make it a monoidal category.

## Main definitions

* `CommFrobeniusAlgebra.monoidalCategories K`: the pair of the two monoidal structures;
* `CommFrobeniusAlgebra.monoidalCategories.sum K`: its first component, the direct sum
  `(A × B, f ⊕ g)`, with unit the zero algebra;
* `CommFrobeniusAlgebra.monoidalCategories.tensor K`: its second component, the tensor product
  `(A ⊗ B, f ⊗ g)`, with unit the field `K` with the identity as its form.
-/

open CategoryTheory

open scoped TensorProduct

universe u

noncomputable section

namespace CommFrobeniusAlgebra

variable {K : Type u} [Field K]

/-- A morphism of Frobenius algebras is an isomorphism: its inverse is the inverse isomorphism of
algebras, which preserves the forms as well. -/
def Hom.toIso {A B : CommFrobeniusAlgebra.{u, u} K} (φ : A ⟶ B) : A ≅ B where
  hom := φ
  inv := ⟨φ.toAlgEquiv.symm, fun b => by
    rw [← φ.form_apply, AlgEquiv.apply_symm_apply]⟩
  hom_inv_id := Hom.ext (AlgEquiv.ext fun a => φ.toAlgEquiv.symm_apply_apply a)
  inv_hom_id := Hom.ext (AlgEquiv.ext fun b => φ.toAlgEquiv.apply_symm_apply b)

/-! ### The tensor product -/

/-- The tensor product of two Frobenius algebras `(A, f)` and `(B, g)`: the algebra `A ⊗ B` with
the form `a ⊗ b ↦ f a * g b`. -/
@[reducible]
def tensor (A B : CommFrobeniusAlgebra.{u, u} K) : CommFrobeniusAlgebra.{u, u} K where
  carrier := A ⊗[K] B
  form := LinearMap.mul' K K ∘ₗ TensorProduct.map A.form B.form
  isFrobeniusForm := A.isFrobeniusForm.tensor B.isFrobeniusForm

/-- The field `K` as a Frobenius algebra over itself: its form is the identity. -/
@[reducible]
def ground (K : Type u) [Field K] : CommFrobeniusAlgebra.{u, u} K where
  carrier := K
  form := LinearMap.id
  isFrobeniusForm := LinearMap.IsFrobeniusForm.id

/-- The tensor product `φ ⊗ ψ` of two morphisms of Frobenius algebras. -/
def Hom.tensor {A A' B B' : CommFrobeniusAlgebra.{u, u} K} (φ : A ⟶ A') (ψ : B ⟶ B') :
    A.tensor B ⟶ A'.tensor B' where
  toAlgEquiv := Algebra.TensorProduct.congr φ.toAlgEquiv ψ.toAlgEquiv
  form_apply x := by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp [CommFrobeniusAlgebra.tensor, φ.form_apply, ψ.form_apply]
    | add x y hx hy => simp only [map_add, hx, hy]

/-- The associativity isomorphism `(A ⊗ B) ⊗ C ≅ A ⊗ (B ⊗ C)`, which sends `(a ⊗ b) ⊗ c` to
`a ⊗ (b ⊗ c)`. -/
def tensorAssoc (A B C : CommFrobeniusAlgebra.{u, u} K) :
    (A.tensor B).tensor C ⟶ A.tensor (B.tensor C) where
  toAlgEquiv := Algebra.TensorProduct.assoc K K K A B C
  form_apply x := by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul y c =>
      induction y using TensorProduct.induction_on with
      | zero => simp
      | tmul a b => simp [CommFrobeniusAlgebra.tensor, mul_assoc]
      | add y z hy hz => simp only [TensorProduct.add_tmul, map_add, hy, hz]
    | add x y hx hy => simp only [map_add, hx, hy]

/-- The isomorphism `K ⊗ A ≅ A`, which sends `k ⊗ a` to `k • a`. -/
def tensorLeftUnit (A : CommFrobeniusAlgebra.{u, u} K) : (ground K).tensor A ⟶ A where
  toAlgEquiv := Algebra.TensorProduct.lid K A
  form_apply x := by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul k a => simp [CommFrobeniusAlgebra.tensor, ground]
    | add x y hx hy => simp only [map_add, hx, hy]

/-- The isomorphism `A ⊗ K ≅ A`, which sends `a ⊗ k` to `k • a`. -/
def tensorRightUnit (A : CommFrobeniusAlgebra.{u, u} K) : A.tensor (ground K) ⟶ A where
  toAlgEquiv := Algebra.TensorProduct.rid K K A
  form_apply x := by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a k => simp [CommFrobeniusAlgebra.tensor, ground, mul_comm]
    | add x y hx hy => simp only [map_add, hx, hy]

/-- Two morphisms from a tensor product are equal when they agree on the elements `a ⊗ b`. -/
theorem Hom.ext_tensor {A B C : CommFrobeniusAlgebra.{u, u} K} {φ ψ : A.tensor B ⟶ C}
    (h : ∀ (a : A) (b : B), φ.toAlgEquiv (a ⊗ₜ[K] b) = ψ.toAlgEquiv (a ⊗ₜ[K] b)) : φ = ψ := by
  refine Hom.ext (AlgEquiv.ext fun x => ?_)
  induction x using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero]
  | tmul a b => exact h a b
  | add x y hx hy => rw [map_add, map_add, hx, hy]

/-- Two morphisms from a triple tensor product are equal when they agree on the elements
`(a ⊗ b) ⊗ c`. -/
theorem Hom.ext_tensor₃ {A B C D : CommFrobeniusAlgebra.{u, u} K}
    {φ ψ : (A.tensor B).tensor C ⟶ D}
    (h : ∀ (a : A) (b : B) (c : C),
      φ.toAlgEquiv ((a ⊗ₜ[K] b) ⊗ₜ[K] c) = ψ.toAlgEquiv ((a ⊗ₜ[K] b) ⊗ₜ[K] c)) : φ = ψ := by
  refine Hom.ext_tensor fun x c => ?_
  induction x using TensorProduct.induction_on with
  | zero => rw [TensorProduct.zero_tmul, map_zero, map_zero]
  | tmul a b => exact h a b c
  | add x y hx hy => rw [TensorProduct.add_tmul, map_add, map_add, hx, hy]

/-- Two morphisms from a fourfold tensor product are equal when they agree on the elements
`((a ⊗ b) ⊗ c) ⊗ d`. -/
theorem Hom.ext_tensor₄ {A B C D E : CommFrobeniusAlgebra.{u, u} K}
    {φ ψ : ((A.tensor B).tensor C).tensor D ⟶ E}
    (h : ∀ (a : A) (b : B) (c : C) (d : D),
      φ.toAlgEquiv (((a ⊗ₜ[K] b) ⊗ₜ[K] c) ⊗ₜ[K] d) =
        ψ.toAlgEquiv (((a ⊗ₜ[K] b) ⊗ₜ[K] c) ⊗ₜ[K] d)) : φ = ψ := by
  refine Hom.ext_tensor₃ fun x c d => ?_
  induction x using TensorProduct.induction_on with
  | zero => rw [TensorProduct.zero_tmul, TensorProduct.zero_tmul, map_zero, map_zero]
  | tmul a b => exact h a b c d
  | add x y hx hy =>
    rw [TensorProduct.add_tmul, TensorProduct.add_tmul, map_add, map_add, hx, hy]

/-- The tensor product of Frobenius algebras, with the field as unit and the standard
associativity and unit isomorphisms. -/
@[reducible]
def tensorMonoidalCategoryStruct (K : Type u) [Field K] :
    MonoidalCategoryStruct (CommFrobeniusAlgebra.{u, u} K) where
  tensorObj := tensor
  whiskerLeft A _ _ ψ := Hom.tensor (𝟙 A) ψ
  whiskerRight φ B := Hom.tensor φ (𝟙 B)
  tensorHom := Hom.tensor
  tensorUnit := ground K
  associator A B C := (tensorAssoc A B C).toIso
  leftUnitor A := (tensorLeftUnit A).toIso
  rightUnitor A := (tensorRightUnit A).toIso

/-! ### The direct sum -/

/-- The direct sum of two Frobenius algebras `(A, f)` and `(B, g)`: the product algebra `A × B`,
with the componentwise operations, and the form `(a, b) ↦ f a + g b`. -/
@[reducible]
def sum (A B : CommFrobeniusAlgebra.{u, u} K) : CommFrobeniusAlgebra.{u, u} K where
  carrier := A × B
  form := A.form.coprod B.form
  isFrobeniusForm := A.isFrobeniusForm.coprod B.isFrobeniusForm

/-- The zero algebra over `K`, of dimension zero, as a Frobenius algebra: its form is zero. -/
@[reducible]
def zero (K : Type u) [Field K] : CommFrobeniusAlgebra.{u, u} K where
  carrier := PUnit.{u + 1}
  form := 0
  isFrobeniusForm := LinearMap.IsFrobeniusForm.of_subsingleton 0

/-- The direct sum `φ ⊕ ψ` of two morphisms of Frobenius algebras, which acts componentwise. -/
def Hom.sum {A A' B B' : CommFrobeniusAlgebra.{u, u} K} (φ : A ⟶ A') (ψ : B ⟶ B') :
    A.sum B ⟶ A'.sum B' where
  toAlgEquiv := AlgEquiv.prodCongr φ.toAlgEquiv ψ.toAlgEquiv
  form_apply x := by
    simp [CommFrobeniusAlgebra.sum, φ.form_apply, ψ.form_apply]

/-- The associativity isomorphism `(A ⊕ B) ⊕ C ≅ A ⊕ (B ⊕ C)`, which sends `((a, b), c)` to
`(a, (b, c))`. -/
def sumAssoc (A B C : CommFrobeniusAlgebra.{u, u} K) :
    (A.sum B).sum C ⟶ A.sum (B.sum C) where
  toAlgEquiv := AlgEquiv.ofLinearEquiv (LinearEquiv.prodAssoc K A B C) rfl fun _ _ => rfl
  form_apply x := by
    show A.form x.1.1 + (B.form x.1.2 + C.form x.2) = A.form x.1.1 + B.form x.1.2 + C.form x.2
    rw [add_assoc]

/-- The isomorphism `0 ⊕ A ≅ A`, which sends `(0, a)` to `a`. -/
def sumLeftUnit (A : CommFrobeniusAlgebra.{u, u} K) : (zero K).sum A ⟶ A where
  toAlgEquiv := AlgEquiv.uniqueProd
  form_apply x := by
    simp [CommFrobeniusAlgebra.sum, zero]

/-- The isomorphism `A ⊕ 0 ≅ A`, which sends `(a, 0)` to `a`. -/
def sumRightUnit (A : CommFrobeniusAlgebra.{u, u} K) : A.sum (zero K) ⟶ A where
  toAlgEquiv := AlgEquiv.prodUnique
  form_apply x := by
    simp [CommFrobeniusAlgebra.sum, zero]

/-- The direct sum of Frobenius algebras, with the zero algebra as unit and the standard
associativity and unit isomorphisms. -/
@[reducible]
def sumMonoidalCategoryStruct (K : Type u) [Field K] :
    MonoidalCategoryStruct (CommFrobeniusAlgebra.{u, u} K) where
  tensorObj := sum
  whiskerLeft A _ _ ψ := Hom.sum (𝟙 A) ψ
  whiskerRight φ B := Hom.sum φ (𝟙 B)
  tensorHom := Hom.sum
  tensorUnit := zero K
  associator A B C := (sumAssoc A B C).toIso
  leftUnitor A := (sumLeftUnit A).toIso
  rightUnitor A := (sumRightUnit A).toIso

/-! ### The two monoidal structures -/

/-- The monoidal structure on the category of Frobenius algebras over the field `K` given by the
tensor product: the product of `(A, f)` and `(B, g)` is the algebra `A ⊗ B` over `K` with the form
`f ⊗ g`, which sends `a ⊗ b` to `f a * g b`; the unit object is `K` as a Frobenius algebra over
itself, with the identity as its form; the associativity and unit isomorphisms are the standard
ones of the tensor product, `(a ⊗ b) ⊗ c ↦ a ⊗ (b ⊗ c)`, `k ⊗ a ↦ k • a` and `a ⊗ k ↦ k • a`. -/
@[reducible]
def monoidalCategories.tensor (K : Type u) [Field K] :
    MonoidalCategory (CommFrobeniusAlgebra.{u, u} K) :=
  letI := tensorMonoidalCategoryStruct K
  MonoidalCategory.ofTensorHom
    (id_tensorHom_id := fun _ _ => Hom.ext_tensor fun _ _ => rfl)
    (id_tensorHom := fun _ _ _ _ => rfl)
    (tensorHom_id := fun _ _ => rfl)
    (tensorHom_comp_tensorHom := fun _ _ _ _ => Hom.ext_tensor fun _ _ => rfl)
    (associator_naturality := fun _ _ _ => Hom.ext_tensor₃ fun _ _ _ => rfl)
    (leftUnitor_naturality := fun φ => Hom.ext_tensor fun k a => (map_smul φ.toAlgEquiv k a).symm)
    (rightUnitor_naturality := fun φ => Hom.ext_tensor fun a k => (map_smul φ.toAlgEquiv k a).symm)
    (pentagon := fun _ _ _ _ => Hom.ext_tensor₄ fun _ _ _ _ => rfl)
    (triangle := fun _ _ => Hom.ext_tensor₃ fun a k b => by
      show a ⊗ₜ[K] (k • b) = (k • a) ⊗ₜ[K] b
      rw [TensorProduct.smul_tmul])

/-- The monoidal structure on the category of Frobenius algebras over the field `K` given by the
direct sum: the product of `(A, f)` and `(B, g)` is the algebra `A × B` with the componentwise
operations and the form `(a, b) ↦ f a + g b`; the unit object is the zero algebra, of dimension
zero; the associativity and unit isomorphisms are the standard ones of the product,
`((a, b), c) ↦ (a, (b, c))`, `(0, a) ↦ a` and `(a, 0) ↦ a`. -/
@[reducible]
def monoidalCategories.sum (K : Type u) [Field K] :
    MonoidalCategory (CommFrobeniusAlgebra.{u, u} K) :=
  letI := sumMonoidalCategoryStruct K
  MonoidalCategory.ofTensorHom
    (id_tensorHom_id := fun _ _ => rfl)
    (id_tensorHom := fun _ _ _ _ => rfl)
    (tensorHom_id := fun _ _ => rfl)
    (tensorHom_comp_tensorHom := fun _ _ _ _ => rfl)
    (associator_naturality := fun _ _ _ => rfl)
    (leftUnitor_naturality := fun _ => rfl)
    (rightUnitor_naturality := fun _ => rfl)
    (pentagon := fun _ _ _ _ => rfl)
    (triangle := fun _ _ => rfl)

/-- The two monoidal structures on the category of Frobenius algebras over the field `K`, as a
pair.

The first component is given by the direct sum: the product of `(A, f)` and `(B, g)` is the
algebra `A × B` with the form `(a, b) ↦ f a + g b`, and the unit object is the zero algebra, of
dimension zero.  The second component is given by the tensor product: the product of `(A, f)` and
`(B, g)` is the algebra `A ⊗ B` over `K` with the form `f ⊗ g`, which sends `a ⊗ b` to
`f a * g b`, and the unit object is `K` as a Frobenius algebra over itself, with the identity as
its form.  In both, the associativity and unit isomorphisms are the standard ones of the product
and of the tensor product.

See more: standard textbooks
Convention: a Frobenius algebra is commutative and finite-dimensional with its form as part of the data, and a morphism is an isomorphism of algebras preserving the forms, as in `CommFrobeniusAlgebra`; algebras and field lie in one universe. -/
def monoidalCategories (K : Type u) [Field K] :
    MonoidalCategory (CommFrobeniusAlgebra.{u, u} K) ×
      MonoidalCategory (CommFrobeniusAlgebra.{u, u} K) :=
  (monoidalCategories.sum K, monoidalCategories.tensor K)

end CommFrobeniusAlgebra
