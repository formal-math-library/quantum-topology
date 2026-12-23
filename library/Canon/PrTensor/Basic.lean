/-
Tensor categories in the presentable setting and cp-rigidity.
-/
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import Mathlib.CategoryTheory.Presentable.LocallyPresentable
import Canon.PrTensor.CompactProjective

/-!
# Tensor categories in locally presentable linear categories

* `PrTensor.IsPrTensor k A`: a monoidal structure on a locally presentable `k`-linear
  category whose tensor product is bilinear and cocontinuous in each variable. A braided
  tensor category is such a category with Mathlib's `BraidedCategory`.
* `PrTensor.IsCpRigid k A`: enough compact projectives, all of them with both duals.
-/

namespace PrTensor

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe u

variable (k : Type u) [Field k] (A : Type (u + 1)) [Category.{u} A] [Preadditive A]
  [Linear k A] [MonoidalCategory A]

/-- A tensor category in the presentable setting: a monoidal structure on a locally
presentable `k`-linear category whose tensor product is additive and `k`-linear in each
variable and preserves small colimits in each variable. The unit, the associator and the
unitors, subject to the pentagon and the triangle, are those of the monoidal structure.
Neither duals nor any condition on the unit object are part of this notion.

Convention: the tensor product is a functor of two variables, linear and cocontinuous in each; by the universal property of the Deligne–Kelly product this is the same datum as the cocontinuous linear functor out of the product of the category with itself of the cited definition

See more: brochier-jordan-snyder-dualizability p.24 -/
class IsPrTensor : Prop where
  locallyPresentable : IsLocallyPresentable.{u} A
  monoidalPreadditiveB : MonoidalPreadditive A
  monoidalLinear : MonoidalLinear k A
  preservesColimits_tensorLeft (x : A) : PreservesColimitsOfSize.{u, u} (tensorLeft x)
  preservesColimits_tensorRight (x : A) : PreservesColimitsOfSize.{u, u} (tensorRight x)

/-- A tensor category in the presentable setting is cp-rigid when it has enough compact
projectives and each compact projective object has a right dual and a left dual.

See more: brochier-jordan-snyder-dualizability p.5 -/
class IsCpRigid : Prop extends IsPrTensor k A where
  hasEnoughCompactProjectives : HasEnoughCompactProjectives k A
  hasRightDual_of_isCompactProjective (x : A) :
    IsCompactProjective k x → Nonempty (HasRightDual x)
  hasLeftDual_of_isCompactProjective (x : A) :
    IsCompactProjective k x → Nonempty (HasLeftDual x)

end PrTensor
