import Canon.StandardForms.AnySize.Algebras.Proofs.SeparableStrings
import Canon.StandardForms.AnySize.Algebras.Proofs.SegalNerve
import Canon.StandardForms.AnySize.Algebras.Proofs.Sufficiency

/-!
# Finite separable algebras give fully dualizable objects

If the nerve of the subobject on finite separable strings has duals, then a family over `⟨1⟩`
with no steps whose algebra is finite separable gives a fully dualizable object in every
symmetric monoidal target of the Morita model.

## Main results

* `StandardForms.AnySize.Algebras.finiteSeparableString_const`
* `StandardForms.AnySize.Algebras.isFullyDualizable_family`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace Morita

namespace StandardForms.AnySize.Algebras

open CobordismGeneral.Algebras

variable {k : Type u} [Field k]

/-- A chain without steps is finite separable when its algebra is. -/
theorem Chain.isFiniteSeparable_point {D : Chain k 0} {B : Alg2.{u} k}
    (e : B.carrier ≃ₐ[k] (D.vertexAlg 0).carrier) (hfin : Module.Finite k B.carrier)
    (hsep : Frobenius.IsSeparableAlgebra k B.carrier) : D.IsFiniteSeparable := by
  refine ⟨fun {i j} hij => ?_, fun i => ?_⟩
  · obtain rfl : i = 0 := Fin.fin_one_eq_zero i
    obtain rfl : j = 0 := Fin.fin_one_eq_zero j
    exact Module.Finite.equiv e.toLinearEquiv
  · obtain rfl : i = 0 := Fin.fin_one_eq_zero i
    exact isSeparableAlgebra_of_algEquiv e hsep

/-- The constant string of a family over `⟨1⟩` without steps is finite separable when the
algebra of the family is. -/
theorem finiteSeparableString_const (F : Family k 1 0) {B : Alg2.{u} k}
    (e : B.carrier ≃ₐ[k] ((F.chain (Labels.single (0 : Fin 1))).vertexAlg 0).carrier)
    (hfin : Module.Finite k B.carrier) (hsep : Frobenius.IsSeparableAlgebra k B.carrier) :
    finiteSeparableString k ((((familyFunctor k).obj (1 : ℕ)).map
      (SimplexCategory.σ (0 : Fin 1)).op).toFunctor.obj F) := fun S =>
  (Family.isFiniteSeparable_of_singles F (fun β => by
    obtain rfl : β = 0 := Fin.fin_one_eq_zero β
    exact Chain.isFiniteSeparable_point e hfin hsep) S).restrict
      (SimplexCategory.σ (0 : Fin 1)).toOrderHom

/-- A family over `⟨1⟩` without steps whose algebra is finite separable gives a fully dualizable
object in every target of the Morita model, once the finite separable part has duals. -/
theorem isFullyDualizable_family {C : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 2}
    (i : gammaDoubleNerve (familyFunctor k) ⟶ C) (hG : IsSegalCategories (familyFunctor k))
    (hd : HasDuals (gammaDoubleNerve (fullSub (familyFunctor k) (finiteSeparableString k))))
    (F : Family k 1 0) {B : Alg2.{u} k}
    (e : B.carrier ≃ₐ[k] ((F.chain (Labels.single (0 : Fin 1))).vertexAlg 0).carrier)
    (hfin : Module.Finite k B.carrier) (hsep : Frobenius.IsSeparableAlgebra k B.carrier) :
    IsFullyDualizable C
      (objMap (i.app (1 : ℕ)) (doubleNervePoint ((familyFunctor k).obj (1 : ℕ)) F)) :=
  isFullyDualizable_of_string i
    (hG.fullSub isStringClosed_finiteSeparableString).isSymmetricMonoidal_gammaDoubleNerve hd
    isStringClosed_finiteSeparableString (finiteSeparableString_const F e hfin hsep)

end StandardForms.AnySize.Algebras
