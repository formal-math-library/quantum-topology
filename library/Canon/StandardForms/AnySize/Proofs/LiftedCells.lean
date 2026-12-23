import Canon.Bordism.Higher.BoundaryTheory
import Canon.CobordismSingularities.LoopMorphisms
import Canon.Lemmas.CobordismSingularities.LoopEvaluation
import Canon.StandardForms.AnySize.Proofs.LiftedConstruction

/-!
# Evaluation at cells with trivial boundary, at lifted targets

The pointed cells of a larger universe are the lifted small ones.  So the values of functors out
of a lifted `Γ`-object into a lifted target at the lift of a cell are the lifted values, and
likewise for targets of arrows out of the unit and for restriction along lifted maps.

## Main results

* `StandardForms.AnySize.eval_liftGamma`: evaluation at a lifted cell.
* `StandardForms.AnySize.loopTarget_liftGamma`: targets in the looping.
* `StandardForms.AnySize.precomp_liftGamma`: restriction along a lifted map.
-/

universe w

open CategoryTheory Simplicial Opposite MonoidalCategory HigherCat CobordismLurie
open CobordismLurie.AnyUniverse CobordismSingularities

noncomputable section

namespace StandardForms.AnySize

variable {n : ℕ} {c c' : Fin n → SimplexCategory}

/-- The pointed cell in a larger universe is the lifted pointed cell. -/
def pointedCellLift (B : UnitPart c) :
    pointedCellDiagram.{w} B ≅ pointedCellDiagram.{0} B ⋙ SSet.uliftFunctor.{w, 0} :=
  NatIso.ofComponents
    (fun _ => NatIso.ofComponents
      (fun _ => Equiv.toIso
        { toFun := fun z => ULift.up.{w, 0} (ULift.up.{0, 0} z.down)
          invFun := fun z => ULift.up.{w, 0} z.down.down
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl })
      fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl)
    fun _ => SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl

variable {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} n}

/-- The lift of a cell with trivial boundary on a part has trivial boundary there. -/
theorem isTrivialOn_up {B : UnitPart c} {p : ((A.obj (1 : ℕ)).obj (op c)) _⦋0⦌}
    (hp : B.IsTrivialOn p) : B.IsTrivialOn (A := liftGamma.{w} A) (ULift.up p) :=
  fun _ φ hφ => congrArg ULift.up (hp φ hφ)

/-- Evaluation at the lift of a cell, with values in a lift, is the lifted evaluation. -/
theorem eval_liftGamma (B : UnitPart c) (p : ((A.obj (1 : ℕ)).obj (op c)) _⦋0⦌)
    (hp : B.IsTrivialOn p) (hp' : B.IsTrivialOn (A := liftGamma.{w} A) (ULift.up p))
    (Z : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) :
    (coherentLift (sourceLiftIso.{w} A (op (zeroIndex n))) Z).hom ≫
        B.eval (A := liftGamma.{w} A) (ULift.up p) hp' (liftGamma.{w} Z) =
      SSet.uliftFunctor.{w, 0}.map (B.eval p hp Z) ≫ (coherentLift (pointedCellLift B) Z).hom := by
  refine coherentLift_precomp _ _ _ _ ?_ Z
  exact NatTrans.ext (funext fun _ => SSet.hom_ext fun _ =>
    ConcreteCategory.hom_ext _ _ fun _ => rfl)

/-- The target of arrows out of the unit of a looping of a lift is the lifted target. -/
theorem loopTarget_liftGamma (i : Fin n) (Z : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) :
    (coherentLift (pointedCellLift (UnitPart.outOfUnit i (morphismIndex n (i.val + 1)))) Z).hom ≫
        loopTarget i (liftGamma.{w} Z) =
      SSet.uliftFunctor.{w, 0}.map (loopTarget i Z) ≫
        (coherentLift (pointedCellLift (UnitPart.looped i.val (morphismIndex n i.val))) Z).hom := by
  refine coherentLift_precomp _ _ _ _ ?_ Z
  exact NatTrans.ext (funext fun _ => SSet.hom_ext fun _ =>
    ConcreteCategory.hom_ext _ _ fun _ => rfl)

/-- Restriction of functors out of a lift into a lift along a lifted map is the lifted
restriction. -/
theorem precomp_liftGamma {A' : SegalGamma ⥤ NUpleSimplicialSpace.{0} n} (ι : A ⟶ A')
    (Z : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) :
    (coherentLift (sourceLiftIso.{w} A' (op (zeroIndex n))) Z).hom ≫
        (symmMonoidalFun.precomp (A := liftGamma.{w} A) (A' := liftGamma.{w} A')
          (Functor.whiskerRight ι _) (liftGamma.{w} Z)).app (op (zeroIndex n)) =
      SSet.uliftFunctor.{w, 0}.map ((symmMonoidalFun.precomp ι Z).app (op (zeroIndex n))) ≫
        (coherentLift (sourceLiftIso.{w} A (op (zeroIndex n))) Z).hom := by
  refine coherentLift_precomp _ _ _ _ ?_ Z
  exact NatTrans.ext (funext fun _ => SSet.hom_ext fun _ =>
    ConcreteCategory.hom_ext _ _ fun _ => rfl)

end StandardForms.AnySize
