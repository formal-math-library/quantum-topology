/-
The Drinfeld centre of a modular category.
-/
import Canon.CategoryTheory.Monoidal.Braided.ReverseCategory
import Canon.TensorCat.Deligne
import Canon.TensorCat.DrinfeldCenter
import Canon.TensorCat.DrinfeldCenter.Embedding
import Canon.TensorCat.Modular
import Canon.TensorCat.Pivotal
import Canon.TensorCat.PivotalTwist
import Canon.TensorCat.ProdBraided
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.Opposite
import Mathlib.CategoryTheory.Preadditive.Opposite
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# The Drinfeld centre of a modular category

The Drinfeld centre of a modular category `C` is the Deligne product of `C` and of `C` with
the reversed braiding, through the two embeddings of `C` into its centre, and also of `C` and
its opposite category, through the duality functor:
`TensorCat.isDeligneProduct_drinfeldCenter_of_isModular`.
-/

open CategoryTheory.PivotalCategoryB (pivotalIso pivotalIso_naturality)

universe w v u

namespace TensorCat

open CategoryTheory MonoidalCategory MonoidalOpposite Opposite

/-- **The Drinfeld centre of a modular category.** Let `C` be a braided category with a
spherical structure that is modular for the twist of that structure, over an algebraically
closed field `k`. Let `T` be the functor from `C × C` to the Drinfeld centre of `C` sending
`(X, Y)` to the tensor product of `X` with the half-braiding `c_{X,–}` and `Y` with the
half-braiding `c_{–,Y}⁻¹`. The centre has an additive structure and a `k`-linear structure
inherited from `C`, in which sums and scalar multiples of morphisms of the centre are those
of `C` (`TensorCat.DrinfeldCenter.IsInherited`), and with every such pair of structures `T`
exhibits the centre as the Deligne product of `C` and `C`, and it is braided when the first
factor carries the braiding `c` of `C` and the second factor is the reverse braided category
(`CategoryTheory.reverseBraidedCategory`), with the braiding `c_{Y,X}⁻¹`.

The second factor may also be taken to be the opposite category (Remark 7.12 of the source).
The identity functor to `C` from `Cᴹᵒᵖ`, the category `C` with the reversed tensor product,
carries a monoidal structure; there is a monoidal equivalence `G` from the opposite category
`Cᵒᵖ` to `Cᴹᵒᵖ` that takes duals, `X ↦ Xᘁ`, on objects; and the functor sending `(X, Y)` to
`T (X, G Y)` carries a monoidal structure and exhibits the centre as the Deligne product of
`C` and `Cᵒᵖ`, where `Cᵒᵖ` is linear with the scalar multiplication of `C`.

Convention: the ground field is algebraically closed, the standing assumption of the source; the simple objects of a modular category then have only scalar endomorphisms.

Catalogue: qt-cor-quantum-double-of-a-modular-category-factors-as-k-k
First proved or stated (we believe): Evans, Kawahigashi (1998), Orbifold subfactors from Hecke algebras II [subfactor setting, after Ocneanu]; Müger (2003), From subfactors to categories and topology II. -/
theorem isDeligneProduct_drinfeldCenter_of_isModular
    {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
    [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
    [BraidedCategory C] [RightRigidCategory C] [PivotalCategoryB C] [IsSpherical C]
    (hC : IsModular k (pivotalTwist C pivotalIso pivotalIso_naturality)) :
    (∃ (_ : Preadditive (DrinfeldCenter C)) (_ : Linear k (DrinfeldCenter C)),
        DrinfeldCenter.IsInherited k C) ∧
      ∀ [Preadditive (DrinfeldCenter C)] [Linear k (DrinfeldCenter C)],
        DrinfeldCenter.IsInherited k C →
          IsDeligneProduct k
              (((DrinfeldCenter.ofBraided C).prod (DrinfeldCenter.ofReverseBraided C)) ⋙
                tensor (DrinfeldCenter C)) ∧
            @IsProdBraided C _ _ _ C _ _ (reverseBraidedCategory C) (DrinfeldCenter C) _ _ _
              (((DrinfeldCenter.ofBraided C).prod (DrinfeldCenter.ofReverseBraided C)) ⋙
                tensor (DrinfeldCenter C)) _ ∧
            ∃ (_ : (unmopFunctor C).Monoidal) (G : Cᵒᵖ ⥤ Cᴹᵒᵖ) (_ : G.Monoidal),
              G.IsEquivalence ∧ (∀ X : C, G.obj (op X) = mop (Xᘁ : C)) ∧
                ∃ _ : (((DrinfeldCenter.ofBraided C).prod
                    (G ⋙ unmopFunctor C ⋙ DrinfeldCenter.ofReverseBraided C)) ⋙
                      tensor (DrinfeldCenter C)).Monoidal,
                  letI : Linear k Cᵒᵖ :=
                    { homModule := fun X Y => (opEquiv X Y).module k
                      smul_comp := fun _ _ _ _ _ _ =>
                        Quiver.Hom.unop_inj (Linear.comp_smul ..)
                      comp_smul := fun _ _ _ _ _ _ =>
                        Quiver.Hom.unop_inj (Linear.smul_comp ..) }
                  IsDeligneProduct k
                    (((DrinfeldCenter.ofBraided C).prod
                        (G ⋙ unmopFunctor C ⋙ DrinfeldCenter.ofReverseBraided C)) ⋙
                      tensor (DrinfeldCenter C)) :=
  sorry

end TensorCat
