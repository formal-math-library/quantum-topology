import Canon.TensorCat.Centralizer.Subcategory
import Canon.TensorCat.DrinfeldCenter
import Canon.TensorCat.BraidedEquivalence
import Canon.TensorCat.SuperTensorProduct
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Witt equivalence over super vector spaces

Let `k` be an algebraically closed field of characteristic zero and `sVec` the symmetric fusion
category of super vector spaces over `k`.  A braided fusion category over `sVec` is a braided
fusion category with a braided full embedding of `sVec` whose image is the Müger centre.  A
fusion category `A` over `sVec` is a fusion category with a braided functor `s` from `sVec` to
its Drinfeld centre `Z(A)` whose composite with the forgetful functor is full and faithful; its
relative centre `Z(A, sVec)` is the centralizer of the image of `s` in `Z(A)`, a braided fusion
category over `sVec` by `s`.  The relative centres play the part that the Drinfeld centres play
for non-degenerate categories: two categories over `sVec` are Witt equivalent when their tensor
products over `sVec` with suitable relative centres are braided equivalent.

## Main definitions

* `TensorCat.IsSuperWittEquivalent.relativeCenter s`: the objects of the Drinfeld centre that
  centralize the image of the functor `s`.
* `TensorCat.IsSuperWittEquivalent.IsRelativeCenter k f`: the category in which `sVec` is
  embedded by `f` is, over `sVec`, the relative centre of a fusion category over `sVec`.
* `TensorCat.IsSuperWittEquivalent k eA eB`: the braided fusion categories over `sVec` in which
  `sVec` is embedded by `eA` and `eB` are Witt equivalent over `sVec`.
-/

universe w v v₁ u u₁ u₂

namespace TensorCat

open CategoryTheory MonoidalCategory

namespace IsSuperWittEquivalent

/-- The relative centre `Z(C, E)` of a monoidal category `C` with a functor `s` from a category
`E` to its Drinfeld centre `Z(C)`, as a class of objects of `Z(C)`: the centralizer of the image
of `s`, that is, the objects `X` of `Z(C)` whose double braiding with every object of `Z(C)`
isomorphic to some `s V` is the identity.  For a fusion category `C` over `sVec`, where `s` is a
braided functor from the super vector spaces, its full subcategory is the braided category
`Z(C, sVec)`. -/
def relativeCenter {E : Type u₁} [Category.{v₁} E] {C : Type u} [Category.{v} C]
    [MonoidalCategory C] (s : E ⥤ DrinfeldCenter C) : ObjectProperty (DrinfeldCenter C) :=
  centralizer s.essImage

instance relativeCenter_isMonoidal {E : Type u₁} [Category.{v₁} E] {C : Type u} [Category.{v} C]
    [MonoidalCategory C] (s : E ⥤ DrinfeldCenter C) : (relativeCenter s).IsMonoidal :=
  centralizer_isMonoidal _

instance relativeCenter_isClosedUnderIsomorphisms {E : Type u₁} [Category.{v₁} E] {C : Type u}
    [Category.{v} C] [MonoidalCategory C] (s : E ⥤ DrinfeldCenter C) :
    (relativeCenter s).IsClosedUnderIsomorphisms :=
  centralizer_isClosedUnderIsomorphisms _

end IsSuperWittEquivalent

/-- The braided fusion category `Z`, over `sVec` by the functor `f`, is the relative centre of a
fusion category over `sVec`: there are a fusion category `A` over `k`, a braided, additive,
`k`-linear functor `s` from `sVec` to the Drinfeld centre `Z(A)` whose composite with the
forgetful functor is full and faithful, and a braided equivalence of `Z` with the centralizer
`Z(A, sVec)` of the image of `s` that carries `f` to `s` up to a monoidal isomorphism. -/
def IsSuperWittEquivalent.IsRelativeCenter (k : Type w) [Field k]
    {Z : Type u} [Category.{v} Z] [Preadditive Z] [Linear k Z] [MonoidalCategory Z]
    [BraidedCategory Z] (f : (SuperVec k).1 ⥤ Z) [f.Braided] : Prop :=
  ∃ (A : Type (v + 1)) (_ : Category.{v} A) (_ : Preadditive A) (_ : Linear k A)
    (_ : MonoidalCategory A) (_ : MonoidalPreadditive A) (_ : MonoidalLinear k A)
    (s : (SuperVec k).1 ⥤ DrinfeldCenter A) (_ : s.Braided)
    (F : Z ⥤ (IsSuperWittEquivalent.relativeCenter s).FullSubcategory) (_ : F.Braided),
    IsFusion k A ∧ s.Additive ∧ s.Linear k ∧
      (s ⋙ DrinfeldCenter.forget A).Full ∧ (s ⋙ DrinfeldCenter.forget A).Faithful ∧
      IsBraidedEquivalence k F ∧
      ∃ α : f ⋙ F ⋙ (IsSuperWittEquivalent.relativeCenter s).ι ≅ s, NatTrans.IsMonoidal α.hom

/-- Two braided fusion categories `A` and `B` over the category `sVec` of super vector spaces
over an algebraically closed field `k` of characteristic zero, in which `sVec` is embedded by
the full and faithful `k`-linear braided functors `eA` and `eB`, are Witt equivalent over
`sVec`.  It is asked that

* the Müger centres of `A` and of `B` are the given copies of `sVec`: the objects isomorphic to
  some `eA V` are exactly those that centralize all objects of `A`, and likewise for `eB`;
* there are braided fusion categories `Z₁` and `Z₂` over `sVec` that are relative centres
  `Z(C₁, sVec)` and `Z(C₂, sVec)` of fusion categories `C₁` and `C₂` over `sVec`
  (`TensorCat.IsSuperWittEquivalent.IsRelativeCenter`);
* a tensor product `P₁` over `sVec` (`TensorCat.IsSuperTensorProduct`) of `A` and `Z₁` and a
  tensor product `P₂` of `B` and `Z₂` are braided equivalent.

Convention: `P₁ ≅ P₂` need not respect the embeddings of `sVec`, which is automatic: they fill both Müger centres, so braided equivalences match fermions, and an embedding of `sVec` is fixed up to isomorphism by the fermion's image; objects of the fusion categories in the universe above morphisms.

See more: standard textbooks
See more: egno-tensor-categories p.280 -/
def IsSuperWittEquivalent (k : Type w) [Field k] [IsAlgClosed k] [CharZero k]
    {A : Type u₁} [Category.{v} A] [Preadditive A] [Linear k A] [MonoidalCategory A]
    [BraidedCategory A] [IsFusion k A]
    {B : Type u₂} [Category.{v} B] [Preadditive B] [Linear k B] [MonoidalCategory B]
    [BraidedCategory B] [IsFusion k B]
    (eA : (SuperVec k).1 ⥤ A) [eA.Braided] [eA.Additive] [eA.Linear k] [eA.Full] [eA.Faithful]
    (eB : (SuperVec k).1 ⥤ B) [eB.Braided] [eB.Additive] [eB.Linear k] [eB.Full] [eB.Faithful] :
    Prop :=
  eA.essImage = mugerCenter A ∧ eB.essImage = mugerCenter B ∧
    ∃ (Z₁ : Type (v + 1)) (_ : Category.{v} Z₁) (_ : Preadditive Z₁) (_ : Linear k Z₁)
      (_ : MonoidalCategory Z₁) (_ : BraidedCategory Z₁) (_ : IsFusion k Z₁)
      (f₁ : (SuperVec k).1 ⥤ Z₁) (_ : f₁.Braided) (_ : f₁.Additive) (_ : f₁.Linear k)
      (_ : f₁.Full) (_ : f₁.Faithful)
      (Z₂ : Type (v + 1)) (_ : Category.{v} Z₂) (_ : Preadditive Z₂) (_ : Linear k Z₂)
      (_ : MonoidalCategory Z₂) (_ : BraidedCategory Z₂) (_ : IsFusion k Z₂)
      (f₂ : (SuperVec k).1 ⥤ Z₂) (_ : f₂.Braided) (_ : f₂.Additive) (_ : f₂.Linear k)
      (_ : f₂.Full) (_ : f₂.Faithful)
      (P₁ : Type (max u₁ (v + 1))) (_ : Category.{v} P₁) (_ : Preadditive P₁) (_ : Linear k P₁)
      (_ : MonoidalCategory P₁) (_ : BraidedCategory P₁)
      (P₂ : Type (max u₂ (v + 1))) (_ : Category.{v} P₂) (_ : Preadditive P₂) (_ : Linear k P₂)
      (_ : MonoidalCategory P₂) (_ : BraidedCategory P₂),
      IsSuperWittEquivalent.IsRelativeCenter k f₁ ∧ IsSuperWittEquivalent.IsRelativeCenter k f₂ ∧
        IsSuperTensorProduct k eA f₁ P₁ ∧ IsSuperTensorProduct k eB f₂ P₂ ∧
        IsBraidedEquivalent k P₁ P₂

end TensorCat
