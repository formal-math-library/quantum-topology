/-
Tensor categories in the sense of Brochier, Jordan and Snyder, under that name.
-/
import Canon.PrTensor.DeligneKelly
import Mathlib.CategoryTheory.Monoidal.Category

/-!
# Tensor categories

* `PrTensor.IsTensorCategory k A`: the monoidal `k`-linear category `A` is a tensor category,
  a monoidal category in locally presentable linear categories: `A` is locally presentable
  and its tensor product is cocontinuous and linear in each variable.
-/

namespace PrTensor

open CategoryTheory MonoidalCategory

universe u

/-- A monoidal `k`-linear category `A` is a tensor category, in the sense of monoidal
categories in locally presentable linear categories, when `A` is locally presentable and its
tensor product, as a functor of two variables, is cocontinuous bilinear: additive and
`k`-linear in each variable, and preserving small colimits in each variable. The unit object,
the associator and the two unitors, with the pentagon and the triangle identities, are those
of the monoidal structure of `A`. No duals are asked for and nothing is asked of the unit
object, so this is not the notion of a finite rigid tensor category.

Convention: the tensor product is taken as a functor of two variables, linear and cocontinuous in each; by the universal property of the Deligne–Kelly product this is the same datum as a cocontinuous linear functor out of the product of the category with itself

See more: brochier-jordan-snyder-dualizability p.24
See more: brochier-jordan-snyder-dualizability p.25
See more: brochier-jordan-snyder-dualizability p.24 -/
def IsTensorCategory (k : Type u) [Field k] (A : Type (u + 1)) [Category.{u} A]
    [Preadditive A] [Linear k A] [MonoidalCategory A] : Prop :=
  IsLocallyPresentable.{u} A ∧ IsCocontinuousBilinear k (curriedTensor A)

end PrTensor
