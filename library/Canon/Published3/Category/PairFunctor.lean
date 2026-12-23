/-
The canonical functor from two copies of a braided category to the Drinfeld centre.
-/
import Canon.TensorCat.DrinfeldCenter.Embedding

/-!
# The canonical functor to the Drinfeld centre of a braided category

A braided category `C` with braiding `c` embeds in its Drinfeld centre in two ways: with the
half-braidings `c_{X,–}` and with the half-braidings `c_{–,Y}⁻¹`.  The products of the values of the
two embeddings give a functor of two variables.

## Main definition

* `Published3.DrinfeldCenter.pairFunctor`: this functor.
-/

noncomputable section

namespace Published3.DrinfeldCenter

open CategoryTheory MonoidalCategory TensorCat.DrinfeldCenter

universe v u

variable (C : Type u) [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- The canonical functor to the Drinfeld centre of a category `C` with a braiding `c`, from two
copies of `C`, where the second copy has the reversed braiding.  It sends `(X, Y)` to `X ⊗ Y` with
the half-braiding that moves an object `Z` past `Y` by `c_{Z,Y}⁻¹` and past `X` by `c_{X,Z}`; this
is the tensor product in the centre of `(X, c_{X,–})` and `(Y, c_{–,Y}⁻¹)`.

See more: muger-subfactors-categories-ii p.48
See more: egno-tensor-categories p.225
Convention: a functor of two variables stands for the functor on the product `C ⊠ C^rev` that it induces. -/
def pairFunctor : C × C ⥤ TensorCat.DrinfeldCenter C :=
  (ofBraided C).prod (ofReverseBraided C) ⋙ tensor (TensorCat.DrinfeldCenter C)

/-- The canonical functor to the Drinfeld centre is monoidal. -/
instance monoidalPairFunctor : (pairFunctor C).Monoidal :=
  inferInstanceAs (((ofBraided C).prod (ofReverseBraided C)) ⋙
    tensor (TensorCat.DrinfeldCenter C)).Monoidal

end Published3.DrinfeldCenter
