import Canon.TensorCat.Deligne
import Canon.TensorCat.Modular
import Canon.TensorCat.ProdBraided
import Canon.TensorCat.ProdTwist

/-!
# The Deligne product of two modular categories

For modular categories `C` and `D` the Deligne product `C ⊠ D` has the pairs `X ⊠ Y` of an
object of `C` and an object of `D`, and their finite direct sums, as objects; the morphisms
from `X ⊠ Y` to `X' ⊠ Y'` are the tensor product `Hom(X, X') ⊗ Hom(Y, Y')`; and the tensor
product, the unit object, the duals, the braiding and the twist are those of `C` and `D` in
each coordinate, extended bilinearly to direct sums.  It is again a modular category.

The category `C ⊠ D` is not constructed here.  As for the Deligne product of linear categories
(`TensorCat.IsDeligneProduct`), the product is the property
`TensorCat.IsModularDeligneProduct k T θ θ' θE` of a monoidal functor `T : C × D ⥤ E` to a
braided category `E` with duals, whose tensor product is bilinear on morphisms, and of an
automorphism `θE` of the identity functor of `E`: the object `X ⊠ Y` is `T (X, Y)` and the
morphism `f ⊠ g` is `T (f, g)`.

## Main definitions

* `TensorCat.IsModularDeligneProduct k T θ θ' θE`: the functor `T` exhibits `E`, with its
  braiding and with `θE`, as the Deligne product of the modular categories `C` and `D` with
  twists `θ` and `θ'`.
-/

universe w v u₁ u₂ u₃

namespace TensorCat

open CategoryTheory MonoidalCategory

variable (k : Type w) [Field k]
  {C : Type u₁} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C]
  {D : Type u₂} [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [BraidedCategory D] [RightRigidCategory D]
  {E : Type u₃} [Category.{v} E] [Preadditive E] [Linear k E] [MonoidalCategory E]
  [BraidedCategory E]

/-- The Deligne product of two modular categories.  The source's own construction is one: for all
modular `C` and `D` the category `TensorCat.DeligneProduct k C D` of formal direct sums of pairs
`(X, Y)`, with the structure of `C` and `D` taken in each coordinate (written out in
`TensorCat.DeligneProduct.formalSums_structure`), satisfies this definition
(`TensorCat.DeligneProduct.isModularDeligneProduct`).  Conversely, every `E` that satisfies it is
equivalent to that category, with its braiding, its twist and the objects `X ⊠ Y`
(`TensorCat.IsModularDeligneProduct.exists_braidedEquivalence_formalSums`).

In detail, let `C` and `D` be braided monoidal `k`-linear categories with duals and with
automorphisms `θ` and `θ'` of their identity functors, and let `E` be a braided monoidal `k`-linear
category with duals, whose tensor product is additive and `k`-linear in each variable on morphisms,
with an automorphism `θE` of its identity functor.  A monoidal functor `T : C × D ⥤ E`, where
`C × D` has the tensor product `(X, Y) ⊗ (X', Y') = (X ⊗ X', Y ⊗ Y')` and the unit object `(𝟙, 𝟙)`,
exhibits `E` as the Deligne product `C ⊠ D` of the modular categories `C` and `D`, with
`X ⊠ Y = T (X, Y)` and `f ⊠ g = T (f, g)`, when

* `C` with the twist `θ` and `D` with the twist `θ'` are modular categories over `k`;
* every object of `E` is a finite direct sum of objects `X ⊠ Y`, and `f ⊗ g ↦ f ⊠ g` is an
  isomorphism from `Hom(X, X') ⊗ₖ Hom(Y, Y')` onto `Hom(X ⊠ Y, X' ⊠ Y')`
  (`TensorCat.IsDeligneProduct`);
* the braiding of `E` at `X ⊠ Y`, `X' ⊠ Y'` is the pair `c_{X,X'} ⊠ c_{Y,Y'}` of the braidings
  of `C` and `D`, under the isomorphisms `(X ⊠ Y) ⊗ (X' ⊠ Y') ≅ (X ⊗ X') ⊠ (Y ⊗ Y')` of the
  monoidal functor `T` (`TensorCat.IsProdBraided`);
* the component of `θE` at `X ⊠ Y` is `θ_X ⊠ θ'_Y` (`TensorCat.IsProdTwist`).

The tensor product of `E` is that of `C` and `D` on the objects `X ⊠ Y` and the morphisms
`f ⊠ g`, since `T` is monoidal, and its bilinear extension on direct sums; the unit object is
`𝟙 ⊠ 𝟙`, and a monoidal functor carries duals to duals, so the dual of `X ⊠ Y` is `X* ⊠ Y*`.
Over an algebraically closed field, `E` with the twist `θE` is then a modular category.

See more: standard textbooks
See more: rowell-wang-math-tqc p.36
Convention: `C ⊠ D` is not constructed: the notion is the property of a braided `k`-linear category `E` with duals and bilinear tensor product, a monoidal functor `T : C × D ⥤ E` and a twist `θE` of being the product, which fixes them up to equivalence. Any field `k` stands for the source's `ℂ`. -/
def IsModularDeligneProduct [MonoidalPreadditive E] [MonoidalLinear k E] [RightRigidCategory E]
    (T : C × D ⥤ E) [T.Monoidal] (θ : 𝟭 C ≅ 𝟭 C) (θ' : 𝟭 D ≅ 𝟭 D) (θE : 𝟭 E ≅ 𝟭 E) : Prop :=
  IsModular k θ ∧ IsModular k θ' ∧ IsDeligneProduct k T ∧ IsProdBraided T ∧
    IsProdTwist T θ θ' θE

end TensorCat
