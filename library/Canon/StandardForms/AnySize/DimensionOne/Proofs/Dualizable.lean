import Canon.CobordismLow.DimensionOne
import Canon.CobordismLurie.AnyUniverse.Proofs.Assembly.FramedTheories
import Canon.Lemmas.CobordismLow.DimensionOne.FullyDualizable

/-!
# Lifted framed theories and dualizable objects in dimension one

In dimension one the fully dualizable objects are the dualizable ones, so evaluation of the lifted
framed theories takes dualizable values and is an equivalence onto their components.

## Main results

* `StandardForms.AnySize.exists_equivalence_dualizableCore`
* `StandardForms.AnySize.isDualizable_liftedEvalPoint`
-/

universe w

open CategoryTheory Simplicial Opposite HigherCat HigherBord CobordismLurie

noncomputable section

namespace StandardForms.AnySize

open AnyUniverse

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{w} 1}

/-- In dimension one evaluation of the lifted framed theories at the point is a weak equivalence
onto the dualizable objects. -/
theorem exists_equivalence_dualizableCore (hC : IsSymmetricMonoidalComplete C) :
    ∃ φ : (symmMonoidalFun (liftGamma.{w} (PBordFrGamma 1 1)) C).core ⟶
        (CobordismLow.dualizableCore hC : SSet.{w}),
      φ ≫ (CobordismLow.dualizableCore hC).ι = liftedEvalPoint 1 C ∧ IsWeakEquivalence φ :=
  CobordismLow.DualLink.dualizableCore_eq_fullyDualizableCore hC ▸
    exists_equivalence_liftedEvalPoint le_rfl hC

/-- In dimension one the value of a lifted framed theory at the positively framed point has a
dual in the homotopy category of the target. -/
theorem isDualizable_liftedEvalPoint (hC : IsSymmetricMonoidalComplete C)
    (Z : (symmMonoidalFun (liftGamma.{w} (PBordFrGamma 1 1)) C).Obj) :
    CobordismLow.IsDualizable hC.1 ((liftedEvalPoint 1 C).app (op ⦋0⦌) Z) := by
  obtain ⟨φ, hφ, -⟩ := exists_equivalence_liftedEvalPoint le_rfl hC
  refine (CobordismLow.DualLink.isDualizable_iff_isFullyDualizable hC.1 _).2 ?_
  rw [← hφ]
  exact isFullyDualizable_ι_app hC (φ.app (op ⦋0⦌) Z)

end StandardForms.AnySize
