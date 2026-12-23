/-
Condensation of a boson of order two.
-/
import Canon.TensorCat.Centralizer.Subcategory
import Canon.TensorCat.Condensable
import Canon.TensorCat.LocalModule.Braided
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

/-!
# Condensation of a boson

A boson `b` of order two in a modular category `C` generates a copy of the representations of `ℤ/2`.
Its condensation is the new modular category in which `b` has become the unit object: the category
of local modules over the algebra `𝟙 ⊕ b`. Exactly the objects that centralize `b` survive, each one
as a free module.

## Main definitions

* `Published3.IsBosonCondensation k b F`: the functor `F` from the centralizer of `b` is the
  condensation of `b`.
-/

universe w v₁ v₂ u₁ u₂

namespace Published3

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonObj TensorCat

variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] [MonoidalCategory C] [BraidedCategory C]
  [MonoidalPreadditive C] [HasCoequalizers C]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]
  {P : Type u₂} [Category.{v₂} P] [Preadditive P] [MonoidalCategory P] [BraidedCategory P]

/-- The braided functor `F` from the centralizer of the object `b` of `C` to the category `P` is the
**condensation of the boson** `b`.  That is, there are

* the algebra `A = 𝟙 ⊕ b` of functions on `ℤ/2`: a condensable algebra that is the direct sum of the
  unit object, included by the unit of `A`, and of `b`, included by `j`, such that the product of
  `b` with itself is an isomorphism `b ⊗ b ≅ 𝟙`;
* a braided linear equivalence `H` from `P` to the category of local `A`-modules under which `F`
  becomes the functor `X ↦ X ⊗ A` to the free modules: a monoidal natural transformation `u` from
  `X` to the underlying object of `H (F X)` extends to an isomorphism of modules from `X ⊗ A` to
  `H (F X)`.

See more: gustafson-rowell-ruan-metaplectic-property-f p.3
Convention: the trivial component of the de-equivariantization of `C` by `ℤ/2` is taken as the category of local modules over the functions on `ℤ/2`; `C` is any braided `k`-linear category with coequalizers that the tensor product preserves, a modular one in the source. -/
def IsBosonCondensation (k : Type w) [Field k] [Linear k C] [MonoidalLinear k C] [Linear k P] (b : C)
    (F : (centralizer (ObjectProperty.singleton b)).FullSubcategory ⥤ P) [F.Braided] : Prop :=
  ∃ (A : C) (_ : MonObj A) (_ : IsCommMonObj A) (j : b ⟶ A) (ε : b ⊗ b ≅ 𝟙_ C),
    IsCondensable k A ∧ Nonempty (IsColimit (BinaryCofan.mk η[A] j)) ∧
      (j ⊗ₘ j) ≫ μ[A] = ε.hom ≫ η[A] ∧
      ∃ (H : P ⥤ LocalMod A) (_ : H.Braided), H.IsEquivalence ∧ H.Additive ∧ H.Linear k ∧
        ∃ u : (centralizer (ObjectProperty.singleton b)).ι ⟶ F ⋙ H ⋙ LocalMod.forget A,
          NatTrans.IsMonoidal u ∧ ∀ X, IsIso (u.app X ▷ A ≫ ((F ⋙ H).obj X).act)

end Published3
