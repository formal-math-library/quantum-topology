import Canon.TensorCat.Basic
import Canon.TensorCat.Centralizer.Subcategory
import Canon.TensorCat.DrinfeldCenter

/-!
# Fusion categories and braided fusion categories over a symmetric fusion category

A braided fusion category over a symmetric fusion category `E` is a braided fusion category `C`
with a braided equivalence of `E` with its Müger centre, given as a functor from `E` to `C`.  A
fusion category over a symmetric fusion category `E` is a fusion category `A` with a braided
functor `s` from `E` to the Drinfeld centre of `A` whose composite with the forgetful functor
is full and faithful.  Its relative centre `Z(A, E)` is the centralizer of the image of `s` in
the Drinfeld centre.

## Main definitions

* `StandardForms.GaloisSignature.IsBraidedFusionOver k e`: the functor `e` makes `C` a braided
  fusion category over `E`.
* `StandardForms.GaloisSignature.IsFusionOver k s`: the functor `s` makes `A` a fusion
  category over `E`.
* `StandardForms.GaloisSignature.relativeCentre s`: the class of objects of `Z(A, E)`.
-/

universe w v v₁ u u₁

namespace StandardForms.GaloisSignature

open CategoryTheory MonoidalCategory TensorCat

/-- The braided functor `e` from the symmetric fusion category `E` makes `C` a braided fusion
category over `E`, in full a non-degenerate braided fusion category over `E`: both are fusion
categories over `k` and `e` is an additive, `k`-linear, full and faithful functor whose image is
the Müger centre of `C`, so that it is a braided equivalence of `E` with the Müger centre.

Convention: tensor functors are `k`-linear; an equivalence with the Müger centre is given as a full and faithful functor to `C` whose essential image is that centre; the field is arbitrary, where the source has `ℂ`.

See more: nrwz-higher-central-charges p.11 -/
structure IsBraidedFusionOver (k : Type w) [Field k] {E : Type u₁} [Category.{v₁} E]
    [Preadditive E] [Linear k E] [MonoidalCategory E] [SymmetricCategory E] {C : Type u}
    [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [BraidedCategory C]
    (e : E ⥤ C) [e.Braided] : Prop where
  /-- The base `E` is a fusion category. -/
  isFusion_base : IsFusion k E
  /-- The category `C` is a fusion category. -/
  isFusion : IsFusion k C
  /-- The functor is additive. -/
  additive : e.Additive
  /-- The functor is linear. -/
  linear : e.Linear k
  /-- The functor is full. -/
  full : e.Full
  /-- The functor is faithful. -/
  faithful : e.Faithful
  /-- The image of `E` is the Müger centre. -/
  essImage_eq : e.essImage = mugerCenter C

/-- The braided functor `s` from the symmetric fusion category `E` to the Drinfeld centre of
`A` makes `A` a fusion category over `E`: both are fusion categories over `k`, the functor is
additive and `k`-linear, and its composite with the forgetful functor to `A` is full and
faithful.

Convention: tensor functors are `k`-linear, the structures on `Z(A)` being those inherited from `A`; the field is arbitrary, where the source has `ℂ`.

See more: nrwz-higher-central-charges p.10 -/
def IsFusionOver (k : Type w) [Field k] {E : Type u₁} [Category.{v₁} E] [Preadditive E]
    [Linear k E] [MonoidalCategory E] [SymmetricCategory E] {A : Type u} [Category.{v} A]
    [Preadditive A] [Linear k A] [MonoidalCategory A] [MonoidalPreadditive A]
    [MonoidalLinear k A] (s : E ⥤ DrinfeldCenter A) [s.Braided] : Prop :=
  IsFusion k E ∧ IsFusion k A ∧ s.Additive ∧ s.Linear k ∧
    (s ⋙ DrinfeldCenter.forget A).Full ∧ (s ⋙ DrinfeldCenter.forget A).Faithful

/-- The relative centre `Z(A, E)` of a category `A` over `E` by the functor `s`, as a class of
objects of the Drinfeld centre `Z(A)`: the centralizer of the image of `s`, that is, the
objects whose double braiding with every `s V` is the identity.  Its full subcategory is a
braided monoidal category.

Convention: the class is taken for every functor `s`; in the source `s` is a braided functor making `A` a fusion category over `E`.

See more: nrwz-higher-central-charges p.11 -/
abbrev relativeCentre {E : Type u₁} [Category.{v₁} E] {A : Type u} [Category.{v} A]
    [MonoidalCategory A] (s : E ⥤ DrinfeldCenter A) : ObjectProperty (DrinfeldCenter A) :=
  centralizer s.essImage

end StandardForms.GaloisSignature
