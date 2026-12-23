/-
Müger's factorization theorem for modular categories.
-/
import Canon.TensorCat.Centralizer
import Canon.TensorCat.Centralizer.Subcategory
import Canon.TensorCat.Deligne
import Canon.TensorCat.Modular
import Canon.TensorCat.ModularSubcategory
import Canon.TensorCat.ProdBraided
import Canon.TensorCat.RestrictTwist
import Mathlib.CategoryTheory.Monoidal.Subcategory

/-!
# A modular category is the product of a modular subcategory and its centralizer

For a modular subcategory `D` of a modular category `C`, the Müger centralizer of `D` in `C`
is modular, and the tensor product `(Y, X) ↦ Y ⊗ X` exhibits `C` as the Deligne product of `D`
and its centralizer, compatibly with the braidings and the twists:
`TensorCat.isModularSubcategory_centralizer_and_isDeligneProduct`.
-/

universe w v u

namespace TensorCat

open CategoryTheory MonoidalCategory

/-- **Müger's factorization theorem for modular categories.** Let `C` be a modular category
over a field `k`, with twist `θ`, whose simple objects have only scalar endomorphisms, and
let `D` be a modular subcategory of `C`: a fusion subcategory that contains the duals of its
objects and is a modular category for the braiding and the twist inherited from `C`. Then the
Müger centralizer of `D` in `C` is a modular subcategory as well. Moreover the functor
`(Y, X) ↦ Y ⊗ X` from the product of `D` and its centralizer to `C` exhibits `C` as the
Deligne product of these two subcategories, it is braided for the product braiding, and it
carries the pair of inherited twists to the twist of `C`.

Catalogue: qt-lem-m-ger-s-centralizer-factorization-theorem-for-modular-catego
First proved or stated (we believe): Müger (2003), On the structure of modular categories. -/
theorem isModularSubcategory_centralizer_and_isDeligneProduct
    {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
    [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]
    (θ : 𝟭 C ≅ 𝟭 C) (hC : IsModular k θ)
    (hsplit : ∀ X : C, Simple X → Function.Bijective (algebraMap k (End X)))
    (D : ObjectProperty C) [D.IsMonoidal] (hD : IsModularSubcategory k θ D) :
    IsModularSubcategory k θ (centralizer D) ∧
      IsDeligneProduct k ((D.ι.prod (centralizer D).ι) ⋙ tensor C) ∧
      IsProdBraided ((D.ι.prod (centralizer D).ι) ⋙ tensor C) ∧
      ∀ (Y : D.FullSubcategory) (X : (centralizer D).FullSubcategory),
        θ.hom.app (((D.ι.prod (centralizer D).ι) ⋙ tensor C).obj (Y, X)) =
          ((D.ι.prod (centralizer D).ι) ⋙ tensor C).map
            (Prod.mkHom ((restrictTwist D θ).hom.app Y)
              ((restrictTwist (centralizer D) θ).hom.app X)) :=
  sorry

end TensorCat
