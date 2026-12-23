import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# Functors of two variables that are braided for the direct product braiding

For braided monoidal categories `C` and `D`, the product category `C × D` is monoidal
componentwise (Mathlib's `prodMonoidal`), and the pairs `(c_{X,X'}, c_{Y,Y'})` of braidings
form its direct product braiding.  Mathlib has no `BraidedCategory` instance on `C × D`, so
the compatibility of a monoidal functor `T : C × D ⥤ E` with this braiding is stated here
directly, as the property `TensorCat.IsProdBraided T`.

For full monoidal subcategories `K` and `L` of a braided category `C`, the functor
`(X, Y) ↦ X ⊗ Y` from `K × L` to `C` has this property exactly when `K` and `L` centralize
each other; this is how Müger's factorization theorems say that `K ⊠ L → C` is a braided
functor.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory Functor.LaxMonoidal

universe v₁ v₂ v₃ u₁ u₂ u₃

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [BraidedCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] [BraidedCategory D]
  {E : Type u₃} [Category.{v₃} E] [MonoidalCategory E] [BraidedCategory E]

/-- A monoidal functor `T : C × D ⥤ E` of two variables, between braided monoidal
categories, is braided for the direct product braiding of `C × D`: for all objects `X`, `X'`
of `C` and `Y`, `Y'` of `D`, the tensorator `μ` of `T` intertwines the braiding of `E` at
`T (X, Y)`, `T (X', Y')` with the image under `T` of the pair of braidings
`(c_{X,X'}, c_{Y,Y'})`:

`μ_{(X,Y),(X',Y')} ≫ T (c_{X,X'}, c_{Y,Y'}) = c_{T(X,Y),T(X',Y')} ≫ μ_{(X',Y'),(X,Y)}`.

Here `C × D` carries the componentwise tensor product.

See more: muger-subfactors-categories-ii p.47 -/
def IsProdBraided (T : C × D ⥤ E) [T.Monoidal] : Prop :=
  ∀ (X X' : C) (Y Y' : D),
    μ T (X, Y) (X', Y') ≫ T.map (Prod.mkHom (β_ X X').hom (β_ Y Y').hom) =
      (β_ (T.obj (X, Y)) (T.obj (X', Y'))).hom ≫ μ T (X', Y') (X, Y)

end TensorCat
