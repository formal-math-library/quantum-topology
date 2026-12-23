import Canon.StandardForms.AnySize.Algebras.Proofs.Objects
import Canon.StandardForms.AnySize.Algebras.Proofs.SufficiencyFamily

/-!
# The objects of finite separable algebras are fully dualizable

Once the finite separable part of the Morita model has duals, in every target of the model
the object of a finite separable algebra is fully dualizable.

## Main results

* `StandardForms.AnySize.Algebras.isFullyDualizable_algPoint`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace Morita

namespace StandardForms.AnySize.Algebras

open CobordismGeneral.Algebras

variable {k : Type u} [Field k] {C : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 2}
  (i : gammaDoubleNerve (familyFunctor k) ⟶ C) (hG : IsSegalCategories (familyFunctor k))
  (hd : HasDuals (gammaDoubleNerve (fullSub (familyFunctor k) (finiteSeparableString k))))
  {B : Alg2.{u} k} (hfin : Module.Finite k B.carrier)
  (hsep : Frobenius.IsSeparableAlgebra k B.carrier)

include hG hd hfin hsep

/-- The object of a finite separable algebra is fully dualizable in every target of the model. -/
theorem isFullyDualizable_algPoint :
    IsFullyDualizable C (objMap (i.app (1 : ℕ)) (algPoint B)) :=
  isFullyDualizable_family i hG hd (objFamily B) (objFamilyEquiv B) hfin hsep

end StandardForms.AnySize.Algebras
