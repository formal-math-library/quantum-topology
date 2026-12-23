import Canon.StandardForms.AnySize.ConformalNets.Proofs.NetDualizable
import Canon.StandardForms.AnySize.ConformalNets.Proofs.Theories
import Canon.StandardForms.AnySize.ConformalNets.Statements

/-!
# Framed field theories of finite conformal nets, for targets of any size: proof

Finite nets are fully dualizable in every symmetric monoidal 3-fold Segal space that is equivalent
to the 3-category of conformal nets. The framed cobordism hypothesis for targets of any universe
gives the field theories.

## Main results

* `StandardForms.AnySize.conformal_net_theories_proved`: the theorem.
-/

universe w

open CategoryTheory Simplicial Opposite HigherCat HigherBord CobordismLurie StatementNotions
open FieldTheoryResults FieldTheoryResults.ConformalNets

namespace StandardForms.AnySize

-- The instance that the statement elaborates to; other imports would pick an equal one.
attribute [local instance 1100] CategoryTheory.CategoryStruct.toQuiver

/-- **Framed field theories of finite conformal nets, for targets of any size.**

Route: the argument of the source (BDH V, pages 32 to 34). A finite net has its opposite as a dual,
with the evaluation and the coevaluation defect
(`StatementNotions.ConformalNets.exists_exactPairing`); these defects are adjoint on both sides, with
dualisable sectors as units and counits, which have one adjoint on both sides
(`StatementNotions.ConformalNets.exists_adjoint_defects`). The equivalence of tricategories is a
monoidal biequivalence of homotopy 2-categories, so it reflects duals and these adjunctions, and an
object equivalent to a finite net is fully dualizable (`isFullyDualizable_of_net`). The framed
cobordism hypothesis (`cobordism_hypothesis_framed_proved`) gives the field theory and its
uniqueness (`exists_framedTheory_of_isFullyDualizable`, `π₀_mk_eq_of_isEquivalentObj_value`).
Departure: the source says nothing of the size of the target; the target may lie in any universe,
where full dualizability is reduced to small pieces of the target
(`isFullyDualizable_of_adjointsAmong`). -/
theorem conformal_net_theories_proved {S : SpatialTensor} {O : Operations}
    {C : Dicategory ConcreteTwoCategory.smc.{1, 0}} (hS : HasNetTensorCells S C.toCells)
    (hO : IsNetsDicategory O C.toTransformations)
    {T : SegalGamma ⥤ NUpleSimplicialSpace.{w} 3} (hT : IsSymmetricMonoidalComplete T)
    {hV : ∀ m, IsNFoldSegal (T.obj m)}
    {E : Trifunctor (homotopyTricategory (hV (1 : ℕ))) C.tricategory} (hE : E.IsTriequivalence)
    (hM : IsMonoidalPseudofunctor (homotopyWeakMonoid hT.1) (HomotopyTwoCategory.delooping C)
      E.homotopyPseudofunctor)
    (A : FiniteNet) (a : C.tricategory.Obj) (ha : HEq a A) :
    (∃ Z : (symmMonoidalFun (liftGamma.{w} (PBordFrGamma 3 3)) T).Obj,
        AreEquivalent (E.obj ((liftedEvalPoint 3 T).app (op ⦋0⦌) Z)) a) ∧
      ∀ Z Z' : (symmMonoidalFun (liftGamma.{w} (PBordFrGamma 3 3)) T).Obj,
        AreEquivalent (E.obj ((liftedEvalPoint 3 T).app (op ⦋0⦌) Z)) a →
          AreEquivalent (E.obj ((liftedEvalPoint 3 T).app (op ⦋0⦌) Z')) a →
            SSet.π₀.mk (X := (symmMonoidalFun (liftGamma.{w} (PBordFrGamma 3 3)) T).core) Z =
              SSet.π₀.mk (X := (symmMonoidalFun (liftGamma.{w} (PBordFrGamma 3 3)) T).core) Z' := by
  obtain rfl := eq_of_heq (ha.trans
    (StatementNotions.ConformalNets.functorOfEq_obj_heq hO.operations.cells.eq.1.1 A).symm)
  obtain ⟨-, φ, hφ, hw⟩ := (cobordism_hypothesis_framed_proved 3 T hT).1 (by decide)
  have hc := hT.2 (1 : ℕ)
  have hF := E.isBiequivalence_homotopyPseudofunctor hc hE
  let F := classFunctor hT E.homotopyPseudofunctor
  have : F.IsEquivalence := HomotopyOneCategory.isEquivalence_map _ hF
  let G := toHoCat (hX := hT.1.1 (1 : ℕ)) hc
  constructor
  · obtain ⟨x, hx⟩ := hE.exists_areEquivalent _
    obtain ⟨i⟩ := areEquivalent_iff.1 hx
    exact exists_framedTheory_of_isFullyDualizable hT hx
      (isFullyDualizable_of_net hT hF (Trifunctor.isAmbidextrousCell_of_map₂ hc hE) hM hS hO A i)
  · intro Z Z' h h'
    obtain ⟨i⟩ := areEquivalent_iff.1 h
    obtain ⟨i'⟩ := areEquivalent_iff.1 h'
    exact π₀_mk_eq_of_isEquivalentObj_value hT hφ hw (isEquivalentObj_of_hoCat_iso hc
      (G.mapIso (F.preimageIso (X := ⟨⟨_⟩⟩) (Y := ⟨⟨_⟩⟩) (i ≪≫ i'.symm))))

end StandardForms.AnySize
