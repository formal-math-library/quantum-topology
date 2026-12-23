/-
Fusion categories and braided fusion categories over a symmetric category.
-/
import Canon.CategoryTheory.Monoidal.Fusion.CategoryOver
import Canon.TensorCat.Basic

/-!
# Fusion categories over a symmetric category

Let `E` be a symmetric `k`-linear monoidal category, for instance the representations of a finite
group or the super vector spaces.

* `Published.TensorCategory.BraidedFusionCategoryOver k E C`: the braided fusion category `C` is
  over `E`, that is, `E` is embedded in its Müger centre.
* `Published.TensorCategory.FusionCategoryOver k E A`: the fusion category `A` is over `E`, that is,
  `E` is embedded in its Drinfeld centre `Z(A)`.
-/

universe w v v₁ u u₁

open CategoryTheory MonoidalCategory Limits TensorCat

namespace Published.TensorCategory

variable (k : Type w) [Field k] (E : Type u₁) [Category.{v₁} E] [Preadditive E] [Linear k E]
  [MonoidalCategory E] [SymmetricCategory E]

/-- A *braided fusion category over* the symmetric category `E`: a braided fusion category `C`
with a full and faithful, `k`-linear braided functor from `E` to `C` whose values are transparent,
that is, a braided embedding of `E` as a full subcategory of the Müger centre of `C`.

See more: lan-kong-wen-modular-extensions p.12
Convention: the embedding is recorded by the functor to `C` and the condition that its values lie in the Müger centre; embeddings are additive and `k`-linear, `E` need not be fusion itself, and `k` is any field. -/
structure BraidedFusionCategoryOver (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C]
    [MonoidalCategory C] [BraidedCategory C] extends BraidedCategoryOver k E C where
  /-- `C` is a fusion category. -/
  isFusion : IsFusion k C
  /-- The functor from `E` to `C` is full. -/
  [full : toFunctor.Full]
  /-- The functor from `E` to `C` is faithful. -/
  [faithful : toFunctor.Faithful]

variable [HasFiniteBiproducts E] [MonoidalPreadditive E] [MonoidalLinear k E]
  (A : Type u) [Category.{v} A] [Abelian A] [Linear k A] [MonoidalCategory A]
  [MonoidalPreadditive A] [MonoidalLinear k A] [RigidCategory A] [IsFusionCategory k A]

/-- A *fusion category over* the symmetric category `E`, in the strict sense: a fusion category
`A` with a braided embedding of `E` as a full subcategory of its Drinfeld centre `Z(A)`. It is a
fusion category over `E` in the wide sense of `CategoryTheory.FusionCategoryOverSymmetric`, which
asks only for a braided functor from `E` to `Z(A)`, whose functor is full and faithful.

See more: lan-kong-wen-modular-extensions p.27
Convention: embeddings are additive and `k`-linear, `E` need not be fusion itself, and `k` is any field; as `E` is symmetric, it does not matter which of its two braidings the Drinfeld centre carries. -/
structure FusionCategoryOver extends FusionCategoryOverSymmetric k E A where
  /-- The functor from `E` to the Drinfeld centre is full. -/
  [full : toFunctor.Full]
  /-- The functor from `E` to the Drinfeld centre is faithful. -/
  [faithful : toFunctor.Faithful]

end Published.TensorCategory
