import Canon.CobordismGeneral.Algebras.Proofs.Examples
import Canon.StandardForms.AnySize.Algebras.Proofs.Assembly
import Canon.StandardForms.AnySize.Algebras.Proofs.Theories
import Canon.StandardForms.AnySize.Algebras.Proofs.UnitTensor
import Canon.StandardForms.AnySize.Algebras.Statements

/-!
# Framed two-dimensional field theories with values in all algebras over a field: proof

The chains of bimodules over a field, with labels for tensor products, are a functor from Segal's
category to simplicial categories.  A completion of their nerve is the asserted symmetric monoidal
complete 2-fold Segal space.

## Main results

* `StandardForms.AnySize.algebras_proved`: the theorem.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherBord CobordismLurie
open scoped TensorProduct

noncomputable section

namespace StandardForms.AnySize

open CobordismGeneral Morita Algebras

-- The instance that the statement elaborates to; other imports would pick an equal one.
attribute [local instance 1100] CategoryTheory.Bicategory.homCategory

/-- **Framed two-dimensional theories with values in the algebras of any dimension are separable
algebras.**

Route: the thesis takes from Lurie that an algebra which is separable and projective over the
ground ring is fully dualizable, works in a bicategory whose monoidal structure it leaves open, and the framed theorem is added here.  The bicategory is here the completion
`Algebras.exists_completion_moritaModel` of the nerve of chains of bimodules, with
`Algebras.modelHomEquiv` for its categories of arrows and `Algebras.isTensorObj_algPoint` for the
product.  Finite separable algebras are fully dualizable by `Algebras.isFullyDualizable_algPoint`,
their strings having duals (`Algebras.admitsAdjoints_deloopingSpace_finiteSeparable`) and adjoints
(`Algebras.hasAdjoints_finiteSeparable`), conversely by
`Algebras.exists_finiteSeparable_of_isFullyDualizable`.  The framed theorem at n = 2 for targets of
any universe, `CobordismLurie.AnyUniverse.exists_equivalence_liftedEvalPoint`, enters through
`Algebras.exists_theoryClassEquiv`.
Departure: the converse and the model are proved in full, where the thesis states the criterion as
a definition. -/
theorem algebras_proved (k : Type u) [Field k] :
    ∃ C : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 2,
      IsSymmetricMonoidalComplete C ∧
      ∃ obj : Alg2.{u} k → (C.obj (1 : ℕ)).Obj,
        (∀ x : (C.obj (1 : ℕ)).Obj, ∃ A : Alg2.{u} k,
          IsEquivalentObj (C.obj (1 : ℕ)) x (obj A)) ∧
        (∀ A B : Alg2.{u} k, ∀ f g : ((C.obj (1 : ℕ)).homSpace (obj A) (obj B)).Obj,
          IsHomotopicallyDiscrete
            (((C.obj (1 : ℕ)).homSpace (obj A) (obj B)).homSpace f g).core) ∧
        (∃ Φ : ∀ A B : Alg2.{u} k,
            hoCat ((C.obj (1 : ℕ)).homSpace (obj A) (obj B)) ≌ (A ⟶ B),
          (∀ A a, IsIdentityArrow (C.obj (1 : ℕ)) a →
            Nonempty ((Φ A A).functor.obj a ≅ 𝟙 A)) ∧
          ∀ A B D a b c, IsCompositeArrow (C.obj (1 : ℕ)) a b c →
            Nonempty ((Φ A D).functor.obj c ≅
              (Φ A B).functor.obj a ≫ (Φ B D).functor.obj b)) ∧
        TensorCat.IsUnitObj C (m := (1 : ℕ)) (obj ⟨k⟩) ∧
        (∀ A B : Alg2.{u} k,
          TensorCat.IsTensorObj C (obj A) (obj B) (obj ⟨A.carrier ⊗[k] B.carrier⟩)) ∧
        (∀ A : Alg2.{u} k, IsFullyDualizable C (obj A) ↔ ∃ B : Alg2.{u} k,
          Module.Finite k B.carrier ∧ Frobenius.IsSeparableAlgebra k B.carrier ∧
            Nonempty (Bicategory.Equivalence A B)) ∧
        (∃ e : SSet.π₀ (symmMonoidalFun (liftGamma.{u + 1} (PBordFrGamma 2 2)) C).core ≃
            Quot fun B B' : {B : Alg2.{u} k //
                Module.Finite k B.carrier ∧ Frobenius.IsSeparableAlgebra k B.carrier} =>
              Nonempty (Bicategory.Equivalence B.1 B'.1),
          ∀ Z B, e (SSet.π₀.mk Z) = Quot.mk _ B ↔
            IsEquivalentObj (C.obj (1 : ℕ)) ((liftedEvalPoint 2 C).app (op ⦋0⦌) Z) (obj B.1)) ∧
        (∃ Z, IsEquivalentObj (C.obj (1 : ℕ))
          ((liftedEvalPoint 2 C).app (op ⦋0⦌) Z) (obj ⟨k × k⟩)) ∧
        ∀ Z,
          ¬ IsEquivalentObj (C.obj (1 : ℕ))
              ((liftedEvalPoint 2 C).app (op ⦋0⦌) Z) (obj ⟨Polynomial k⟩) ∧
            ¬ IsEquivalentObj (C.obj (1 : ℕ))
              ((liftedEvalPoint 2 C).app (op ⦋0⦌) Z) (obj ⟨DualNumber k⟩) := by
  obtain ⟨C, i, hC, hi⟩ := exists_completion_moritaModel k
  have hfd := isFullyDualizable_completedPoint_iff hi hC.1
  have hval := exists_liftedEvalPoint_iff_isFullyDualizable hC
  refine ⟨C, hC, completedPoint i, exists_isEquivalentObj_completedPoint hi,
    isHomotopicallyDiscrete_completedHomSpace hi, exists_completedHomEquiv hi,
    isUnitObj_algPoint i hC.1, isTensorObj_algPoint i, hfd,
    exists_theoryClassEquiv hC (completedPoint i) _ _
      (fun A B => isEquivalentObj_completedPoint_iff hi A.1 B.1) fun x => ?_,
    (hval _).2 ((hfd _).2 (exists_equivalence_prod k)),
    fun Z => ⟨fun h => not_exists_equivalence_polynomial k ((hfd _).1 ((hval _).1 ⟨Z, h⟩)),
      fun h => not_exists_equivalence_dualNumber k ((hfd _).1 ((hval _).1 ⟨Z, h⟩))⟩⟩
  have eqv := equivalence_isEquivalentObj (hC.1.1 (1 : ℕ))
  obtain ⟨A, hA⟩ := exists_isEquivalentObj_completedPoint hi x
  refine ⟨fun hx => ?_, fun ⟨B, hB⟩ => IsFullyDualizable.of_isEquivalentObj hC.1
    ((hfd B.1).2 ⟨B.1, B.2.1, B.2.2, ⟨Bicategory.Equivalence.id B.1⟩⟩) (eqv.symm hB)⟩
  obtain ⟨B, hB, hs, he⟩ := (hfd A).1 (IsFullyDualizable.of_isEquivalentObj hC.1 hx hA)
  exact ⟨⟨B, hB, hs⟩, eqv.trans hA ((isEquivalentObj_completedPoint_iff hi A B).2 he)⟩

end StandardForms.AnySize
