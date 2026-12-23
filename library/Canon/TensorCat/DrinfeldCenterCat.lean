/-
The Drinfeld centre as a linear monoidal category.
-/
import Canon.TensorCat.DrinfeldCenter
import Canon.TensorCat.LinearMonoidalCat

/-!
# The Drinfeld centre as a linear monoidal category

* `TensorCat.DrinfeldCenter.linearMonoidalCat k C`: the Drinfeld centre of a linear monoidal
  category `C`, bundled with its tensor product and its inherited linear structure; its
  braiding is an instance on it.
-/

noncomputable section

namespace TensorCat.DrinfeldCenter

open CategoryTheory MonoidalCategory

universe w v u

variable (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]

/-- The Drinfeld centre `Z(C)` of a `k`-linear monoidal category `C` as a `k`-linear monoidal
category: its objects are the objects of `C` with a half-braiding, and morphisms are added and
multiplied by scalars as morphisms of `C`.

See more: muger-subfactors-categories-ii p.10 -/
def linearMonoidalCat : LinearMonoidalCat.{w, v, max u v} k where
  carrier := DrinfeldCenter C

/-- The braiding of the centre. -/
instance instBraidedCategoryLinearMonoidalCat : BraidedCategory (linearMonoidalCat k C) :=
  DrinfeldCenter.instBraidedCategory

end TensorCat.DrinfeldCenter
