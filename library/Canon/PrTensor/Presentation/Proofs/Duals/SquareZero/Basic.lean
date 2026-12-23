import Canon.BraidedDualizability.BrFusDuals.Proofs.Objects.UnitCells
import Canon.PrTensor.Presentation.Proofs.Duals.SquareZero.Cocontinuous
import Canon.PrTensor.Presentation.Proofs.Duals.SquareZero.Functors

/-!
# The square-zero extension of a braided tensor category

Pairs of objects of a braided tensor category in the presentable setting, with the product in
which two parts of degree one multiply to zero and the braiding of each summand, form one again.
The part of degree zero and the two inclusions are cocontinuous and linear.

## Main definitions

* `BraidedDualizability.BrTensModel.Duals.sqz`: the extension.
* `BraidedDualizability.BrTensModel.Duals.sqzAug`, `sqzZero`, `sqzOne`: the three functors.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory PrTensor

namespace BraidedDualizability.BrTensModel.Duals

universe u

variable {k : Type u} [Field k] (X : BrTensCat k)

/-- A braided tensor category in the presentable setting has biproducts of two objects. -/
theorem hasBinaryBiproducts : HasBinaryBiproducts X.carrier := by
  have := X.isPrTensor.locallyPresentable
  have := Canon.hasLimitsOfSize_of_isLocallyPresentable X.carrier
  have : HasLimitsOfSize.{0, 0} X.carrier := hasLimitsOfSizeShrink.{0, 0, u, u} X.carrier
  have : HasFiniteBiproducts X.carrier := HasFiniteBiproducts.of_hasFiniteProducts
  exact hasBinaryBiproducts_of_finite_biproducts X.carrier

/-- A braided tensor category in the presentable setting has a zero object. -/
theorem hasZeroObject : HasZeroObject X.carrier := by
  have := X.isPrTensor.locallyPresentable
  have := Canon.hasLimitsOfSize_of_isLocallyPresentable X.carrier
  have : HasLimitsOfSize.{0, 0} X.carrier := hasLimitsOfSizeShrink.{0, 0, u, u} X.carrier
  exact hasZeroObject_of_hasTerminal_object

attribute [local instance] hasBinaryBiproducts hasZeroObject Objects.monoidalPreadditive
  Objects.monoidalLinear

/-- The square-zero extension: pairs `(a, m)` with `(a, m) ⊗ (b, n) = (a ⊗ b, a ⊗ n ⊞ m ⊗ b)`,
braided summand by summand. -/
@[reducible]
def sqz : BrTensCat k where
  carrier := SquareZero X.carrier
  isPrTensor :=
    have := X.isPrTensor.locallyPresentable
    have := X.isPrTensor.preservesColimits_tensorLeft
    have := X.isPrTensor.preservesColimits_tensorRight
    { locallyPresentable := SquareZero.isLocallyPresentable
      monoidalPreadditiveB := inferInstance
      monoidalLinear := inferInstance
      preservesColimits_tensorLeft := SquareZero.preservesColimits_tensorLeft
      preservesColimits_tensorRight := SquareZero.preservesColimits_tensorRight }

/-- The part of degree zero, a braided functor. -/
abbrev sqzAug : (sqz X).carrier ⥤ X.carrier := SquareZero.degZero X.carrier

/-- The inclusion in degree zero, a braided functor. -/
abbrev sqzZero : X.carrier ⥤ (sqz X).carrier := SquareZero.inZero X.carrier

/-- The inclusion in degree one. -/
abbrev sqzOne : X.carrier ⥤ (sqz X).carrier := SquareZero.inOne X.carrier

/-- The part of degree zero is cocontinuous and linear. -/
theorem isCocontinuousLinear_sqzAug :
    Canon.IsCocontinuousLinear k (sqzAug X) :=
  ⟨inferInstanceAs (SquareZero.degZero X.carrier).Additive,
    inferInstanceAs ((SquareZero.degZero X.carrier).Linear k),
    inferInstanceAs (PreservesColimitsOfSize.{u, u} (SquareZero.degZero X.carrier))⟩

end BraidedDualizability.BrTensModel.Duals

end
