import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.CategoryTheory.Monoidal.Internal.Module

namespace AlgebraMonAgreement

open CategoryTheory MonoidalCategory TensorProduct

universe u

variable {k : Type u} [CommRing k] {A : Type u} [AddCommGroup A] [Module k A]

/-- Kock's associativity and unit laws for linear maps `μ : A ⊗ A → A` and `η : k → A`, written
as equations of linear maps (the associator and the unit isomorphisms made explicit), hold
exactly when `μ` and `η` are the multiplication and the unit of a monoid object on `A` in the
monoidal category of `k`-modules. The theorem states this as an equivalence between the three
equations and such a monoid-object structure.
See more: Kock, Frobenius algebras and 2D topological quantum field theories (short version),
§2.1.1, pdf p. 19.
Catalogue: qt-def-associative-unital-algebra. -/
theorem printed_laws_iff_monObj (μ : A ⊗[k] A →ₗ[k] A) (η : k →ₗ[k] A) :
    (μ ∘ₗ TensorProduct.map μ LinearMap.id =
        μ ∘ₗ TensorProduct.map LinearMap.id μ ∘ₗ (TensorProduct.assoc k A A A).toLinearMap ∧
      μ ∘ₗ TensorProduct.map η LinearMap.id = (TensorProduct.lid k A).toLinearMap ∧
      μ ∘ₗ TensorProduct.map LinearMap.id η = (TensorProduct.rid k A).toLinearMap) ↔
    ∃ inst : MonObj (ModuleCat.of k A),
      inst.mul = ModuleCat.ofHom μ ∧ inst.one = ModuleCat.ofHom η := by
  constructor
  · rintro ⟨hassoc, hl, hr⟩
    exact ⟨{ one := ModuleCat.ofHom η
             mul := ModuleCat.ofHom μ
             one_mul := ModuleCat.MonoidalCategory.tensor_ext fun r a =>
               LinearMap.congr_fun hl (r ⊗ₜ a)
             mul_one := ModuleCat.MonoidalCategory.tensor_ext fun a r =>
               LinearMap.congr_fun hr (a ⊗ₜ r)
             mul_assoc := ModuleCat.MonoidalCategory.tensor_ext₃' fun x y z =>
               LinearMap.congr_fun hassoc ((x ⊗ₜ y) ⊗ₜ z) }, rfl, rfl⟩
  · rintro ⟨inst, hμ, hη⟩
    have hassoc := ModuleCat.hom_ext_iff.mp (MonObj.mul_assoc (ModuleCat.of k A))
    have hl := ModuleCat.hom_ext_iff.mp (MonObj.one_mul (ModuleCat.of k A))
    have hr := ModuleCat.hom_ext_iff.mp (MonObj.mul_one (ModuleCat.of k A))
    rw [hμ] at hassoc
    rw [hμ, hη] at hl hr
    exact ⟨hassoc, hl, hr⟩

/-- A pair `(μ, η)` satisfying Kock's associativity and unit laws is the multiplication and unit
of exactly one monoid object on `A` in `k`-modules, and Mathlib's equivalence
`ModuleCat.monModuleEquivalenceAlgebra` turns that monoid object into a Mathlib `k`-algebra on
`A` whose product is `a * b = μ (a ⊗ b)` and whose structure map is `η`. So every printed
`k`-algebra is a Mathlib algebra, with the same multiplication and unit.
See more: Kock, Frobenius algebras and 2D topological quantum field theories (short version),
§2.1.1, pdf p. 19.
Catalogue: qt-def-associative-unital-algebra. -/
theorem monModuleEquivalenceAlgebra_functor_of_printed_laws (μ : A ⊗[k] A →ₗ[k] A)
    (η : k →ₗ[k] A)
    (hassoc : μ ∘ₗ TensorProduct.map μ LinearMap.id =
      μ ∘ₗ TensorProduct.map LinearMap.id μ ∘ₗ (TensorProduct.assoc k A A A).toLinearMap)
    (hl : μ ∘ₗ TensorProduct.map η LinearMap.id = (TensorProduct.lid k A).toLinearMap)
    (hr : μ ∘ₗ TensorProduct.map LinearMap.id η = (TensorProduct.rid k A).toLinearMap) :
    ∃! inst : MonObj (ModuleCat.of k A),
      inst.mul = ModuleCat.ofHom μ ∧ inst.one = ModuleCat.ofHom η ∧
      ∀ a b : A, ∀ r : k,
        (show ModuleCat.monModuleEquivalenceAlgebra.functor.obj ⟨ModuleCat.of k A⟩ from a) *
            (show ModuleCat.monModuleEquivalenceAlgebra.functor.obj ⟨ModuleCat.of k A⟩ from b) =
          μ (a ⊗ₜ b) ∧
        algebraMap k (ModuleCat.monModuleEquivalenceAlgebra.functor.obj ⟨ModuleCat.of k A⟩) r =
          η r := by
  obtain ⟨inst, hμ, hη⟩ := (printed_laws_iff_monObj μ η).mp ⟨hassoc, hl, hr⟩
  refine ⟨inst, ⟨hμ, hη, fun a b r => ⟨?_, ?_⟩⟩,
    fun inst' h => MonObj.ext inst' inst (h.1.trans hμ.symm)⟩
  · change (MonObj.mul (X := ModuleCat.of k A)).hom (a ⊗ₜ b) = μ (a ⊗ₜ b)
    rw [hμ, ModuleCat.hom_ofHom]
  · change (MonObj.one (X := ModuleCat.of k A)).hom r = η r
    rw [hη, ModuleCat.hom_ofHom]

/-- For a Mathlib `k`-algebra `B`, the inverse of Mathlib's equivalence
`ModuleCat.monModuleEquivalenceAlgebra` gives the monoid object whose multiplication is
`LinearMap.mul' k B` and whose unit is `Algebra.linearMap k B`, and these two maps satisfy
Kock's associativity and unit laws: the monoid axioms of that object, read as equations of
linear maps.
See more: Kock, Frobenius algebras and 2D topological quantum field theories (short version),
§2.1.1, pdf p. 19.
Catalogue: qt-def-associative-unital-algebra. -/
theorem monModuleEquivalenceAlgebra_inverse_printed (B : Type u) [Ring B] [Algebra k B] :
    ((ModuleCat.monModuleEquivalenceAlgebra (R := k)).inverse.obj (AlgCat.of k B)).mon.mul =
        ModuleCat.ofHom (LinearMap.mul' k B) ∧
      ((ModuleCat.monModuleEquivalenceAlgebra (R := k)).inverse.obj (AlgCat.of k B)).mon.one =
        ModuleCat.ofHom (Algebra.linearMap k B) ∧
      LinearMap.mul' k B ∘ₗ TensorProduct.map (LinearMap.mul' k B) LinearMap.id =
          LinearMap.mul' k B ∘ₗ TensorProduct.map LinearMap.id (LinearMap.mul' k B) ∘ₗ
            (TensorProduct.assoc k B B B).toLinearMap ∧
        LinearMap.mul' k B ∘ₗ TensorProduct.map (Algebra.linearMap k B) LinearMap.id =
          (TensorProduct.lid k B).toLinearMap ∧
        LinearMap.mul' k B ∘ₗ TensorProduct.map LinearMap.id (Algebra.linearMap k B) =
          (TensorProduct.rid k B).toLinearMap :=
  ⟨rfl, rfl, (printed_laws_iff_monObj (LinearMap.mul' k B) (Algebra.linearMap k B)).mpr
    ⟨((ModuleCat.monModuleEquivalenceAlgebra (R := k)).inverse.obj (AlgCat.of k B)).mon,
      rfl, rfl⟩⟩

end AlgebraMonAgreement
