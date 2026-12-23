import Canon.TensorCat.Basic
import Canon.TensorCat.Deligne
import Canon.TensorCat.DrinfeldCenter.Embedding
import Canon.TensorCat.ProdBraided
import Mathlib.CategoryTheory.Monoidal.NaturalTransformation
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# The canonical functor from `C ⊠ C^op` to the Drinfeld centre

A braided fusion category `C` with braiding `c` embeds into its Drinfeld centre in two ways:
`F₊ = TensorCat.DrinfeldCenter.ofBraided C` is braided for `c`, and
`F₋ = TensorCat.DrinfeldCenter.ofReverseBraided C` is braided for the reversed braiding
`c̃_{X,Y} = c_{Y,X}⁻¹`, that of the category written `C^op`.  Taking the tensor product of the
two in the centre gives the functor of two variables `(X, Y) ↦ F₊ X ⊗ F₋ Y`, and the canonical
functor `G : C ⊠ C^op ⥤ Z(C)` is the braided tensor functor on the Deligne product that
restricts to it: `G (X ⊠ Y) = F₊ X ⊗ F₋ Y`.

The Deligne product is not constructed in this library: a functor `T : C × C ⥤ P` exhibits a
category `P` as `C ⊠ C` when `TensorCat.IsDeligneProduct k T` holds, and `X ⊠ Y` is then
`T (X, Y)`.  For a fusion category over an algebraically closed field this is Deligne's tensor
product.

## Main definition

* `TensorCat.DrinfeldCenter.IsCanonicalFunctor k T G`: the braided tensor functor `G` from `P`
  to the Drinfeld centre of `C` is the canonical functor, for the functor `T` that exhibits
  `P` as `C ⊠ C^op`.
-/

universe w v u u'

namespace TensorCat

open CategoryTheory MonoidalCategory

namespace DrinfeldCenter

/-- The canonical functor `G : C ⊠ C^op ⥤ Z(C)` of a braided fusion category `C` over an
algebraically closed field `k`, with braiding `c`.  The source is a braided `k`-linear monoidal
category `P` with a monoidal functor `T : C × C ⥤ P`, and a braided tensor functor `G` from `P`
to the Drinfeld centre of `C`, that is, a faithful `k`-linear braided monoidal functor, is the
canonical functor for `T` when

* `T` exhibits `P` as the Deligne product of `C` with itself;
* `T` is braided when the first factor carries the braiding `c` and the second factor the
  reversed braiding `c̃_{X,Y} = c_{Y,X}⁻¹`, so that `P` is `C ⊠ C^op` as a braided category;
* `G (X ⊠ Y)` is `F₊ X ⊗ F₋ Y`: there is an isomorphism of monoidal functors from `T ⋙ G` to
  the functor `(X, Y) ↦ F₊ X ⊗ F₋ Y`, the tensor product being that of the centre.

Here `F₊ X` is `X` with the half-braiding `c_{X,–}` and `F₋ Y` is `Y` with the half-braiding
`c_{–,Y}⁻¹`: the embedding of `C` into its centre that is braided for `c`, and the one that is
braided for `c̃`.  The second clause follows from the third, because `G` is faithful and
braided; it is kept to say what the braiding of the source is.

Convention: half-braidings are isomorphisms `X ⊗ U ≅ U ⊗ X`, as in `TensorCat.DrinfeldCenter`, where the source writes `V ⊗ X ≅ X ⊗ V`; in both, `F₊` is the embedding braided for `c` and `F₋` the one braided for `c̃`. A tensor functor is taken `k`-linear and faithful, as every tensor functor between fusion categories is.

See more: dgno-braided-fusion-i p.17
See more: dgno-braided-fusion-i p.17 -/
structure IsCanonicalFunctor (k : Type w) [Field k] [IsAlgClosed k] {C : Type u}
    [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
    [MonoidalLinear k C] [BraidedCategory C] [IsFusion k C] {P : Type u'} [Category.{v} P]
    [Preadditive P] [Linear k P] [MonoidalCategory P] [BraidedCategory P] (T : C × C ⥤ P)
    [T.Monoidal] (G : P ⥤ DrinfeldCenter C) [G.Braided] [G.Additive] [G.Linear k]
    [G.Faithful] : Prop where
  /-- The functor `T` exhibits `P` as the Deligne product `C ⊠ C`. -/
  isDeligneProduct : IsDeligneProduct k T
  /-- The braiding of `P` is that of `C ⊠ C^op`: the braiding of `C` on the first factor and
  the reversed braiding on the second. -/
  isProdBraided : @IsProdBraided C _ _ _ C _ _ (reverseBraiding C) P _ _ _ T _
  /-- On the objects `X ⊠ Y` the functor `G` is `(X, Y) ↦ F₊ X ⊗ F₋ Y`, as a monoidal
  functor. -/
  exists_iso : ∃ e : T ⋙ G ≅
      (ofBraided C).prod (ofReverseBraided C) ⋙ tensor (DrinfeldCenter C),
    NatTrans.IsMonoidal e.hom

end DrinfeldCenter

end TensorCat
