/-
Müger's factorization theorem for braided fusion categories.
-/
import Canon.TensorCat.Basic
import Canon.TensorCat.Centralizer
import Canon.TensorCat.Centralizer.Subcategory
import Canon.TensorCat.Deligne
import Canon.TensorCat.Nondegenerate
import Canon.TensorCat.ProdBraided
import Canon.TensorCat.Subcategory
import Mathlib.CategoryTheory.Monoidal.Subcategory
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# A non-degenerate fusion subcategory splits off its centralizer

For a non-degenerate fusion subcategory `K` of a braided fusion category `C`, the tensor
product `(X, Y) ↦ X ⊗ Y` exhibits `C` as the Deligne product of `K` and its Müger centralizer,
compatibly with the braidings, and `C` is non-degenerate exactly when the centralizer is:
`TensorCat.isDeligneProduct_tensor_centralizer_of_isNondegenerate`.
-/

universe w v u

namespace TensorCat

open CategoryTheory MonoidalCategory

/-- **Müger's factorization theorem for braided fusion categories.** Let `C` be a braided
fusion category over an algebraically closed field `k` of characteristic zero and let `K` be
a fusion subcategory of `C` that is non-degenerate for the braiding inherited from `C`. Then
the functor `(X, Y) ↦ X ⊗ Y` from the product of `K` and its Müger centralizer to `C` exhibits
`C` as the Deligne product of these two subcategories and is braided for the product
braiding. Moreover `C` is non-degenerate if and only if the centralizer of `K`, with the
inherited braiding, is non-degenerate.

Catalogue: qt-thm-a-non-degenerate-fusion-subcategory-splits-off-its-centraliz
First proved or stated (we believe): Müger (2003), On the structure of modular categories; Drinfeld, Gelaki, Nikshych, Ostrik (2010), On braided fusion categories I (general braided case). -/
theorem isDeligneProduct_tensor_centralizer_of_isNondegenerate
    {k : Type w} [Field k] [IsAlgClosed k] [CharZero k]
    {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [BraidedCategory C] [IsFusion k C] (K : ObjectProperty C) [IsFusionSubcategory k K]
    (hK : IsNondegenerate k K.FullSubcategory) :
    (IsDeligneProduct k ((K.ι.prod (centralizer K).ι) ⋙ tensor C) ∧
        IsProdBraided ((K.ι.prod (centralizer K).ι) ⋙ tensor C)) ∧
      (IsNondegenerate k C ↔ IsNondegenerate k (centralizer K).FullSubcategory) :=
  sorry

end TensorCat
