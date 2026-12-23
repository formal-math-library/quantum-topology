import Canon.CobordismLurie.AnyUniverse.Proofs.Assembly.FdPieces
import Canon.StandardForms.AnySize.Proofs.LiftedCells
import Canon.StandardForms.AnySize.Proofs.SmallSupport

/-!
# Restriction and values at cells, from small targets

Let `ι : A ⟶ A'` be a map of small `Γ`-objects in n-uple simplicial spaces.  A functor out of the
lift of `A'` restricts to the lift of `A` and has a value at every arrow of `A'` out of the unit;
the targets of these values are values of the restriction when the targets of the arrows lie in
`A`.  The resulting map to the homotopy fibre product is a weak equivalence for every symmetric
monoidal complete target of any universe as soon as it is one for the small such targets.

## Main results

* `StandardForms.AnySize.isWeakEquivalence_pair_of_small`: the case of one arrow.
* `StandardForms.AnySize.isWeakEquivalence_pairs_of_small`: the case of a family of arrows.
-/

universe w

open CategoryTheory Simplicial Opposite MonoidalCategory HigherCat CobordismLurie
open CobordismLurie.AnyUniverse CobordismSingularities Limits

noncomputable section

namespace StandardForms.AnySize

variable {n : ℕ} {c : Fin n → SimplexCategory}

/-- Pointed cells are small diagrams. -/
theorem isSmallDiagram_pointedCellDiagram (B : UnitPart c) :
    IsSmallDiagram (pointedCellDiagram.{w} B) := fun d _ =>
  inferInstanceAs (Small.{0} (ULift.{w} ((pointedCell B).obj d)))

/-- The space of functors out of a lifted `Γ`-object, as a construction on targets. -/
def functorsFrom (A : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) :
    (SegalGamma ⥤ NUpleSimplicialSpace.{w} n) ⥤ SSet.{w} :=
  coherentFrom (Functor.uncurry.obj (liftGamma.{w} A) ⊗
    (CategoryTheory.Prod.snd SegalGamma (Fin n → SimplexCategory)ᵒᵖ ⋙
      (NUpleSimplicialSpace.cell.{w} n).obj (zeroIndex n)))

/-- Functors out of a lifted `Γ`-object have small support. -/
theorem hasSmallSupport_functorsFrom (A : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) :
    HasSmallSupport (functorsFrom.{w} A) :=
  .coherentFrom (isSmallDiagram_tensor_cell (isSmallDiagram_liftGamma A) (zeroIndex n))

variable {A A' : SegalGamma ⥤ NUpleSimplicialSpace.{0} n}

/-- Restriction of functors along a lifted map, natural in the target. -/
def functorsFromPrecomp (ι : A ⟶ A') : functorsFrom.{w} A' ⟶ functorsFrom.{w} A :=
  coherentFromPrecomp (Functor.uncurry.map (Functor.whiskerRight ι _) ▷ _)

/-- Evaluation of functors at a lifted cell with trivial boundary, natural in the target. -/
def functorsFromEval {B : UnitPart c} {p : ((A.obj (1 : ℕ)).obj (op c)) _⦋0⦌}
    (hp : B.IsTrivialOn p) : functorsFrom.{w} A ⟶ coherentFrom (pointedCellDiagram.{w} B) :=
  coherentFromPrecomp (CartesianMonoidalCategory.lift
    (UnitPart.cellNat (A := liftGamma.{w} A) _ (ULift.up p) (isTrivialOn_up hp)) (toPointCell _))

/-- The target of arrows out of the unit of a looping, natural in the `Γ`-object. -/
def loopTargetNat (i : Fin n) :
    coherentFrom (pointedCellDiagram.{w} (UnitPart.outOfUnit i (morphismIndex n (i.val + 1)))) ⟶
      coherentFrom (pointedCellDiagram.{w} (UnitPart.looped i.val (morphismIndex n i.val))) :=
  coherentFromPrecomp (Functor.whiskerRight
    (pointedCellMap (targetHom i) (outOfUnit_comp_targetHom i))
    (uliftFunctor.{w, 0} ⋙ SimplicialObject.const (Type w)))

variable (ι : A ⟶ A') (i : Fin n)

/-- **Restriction and the value at an arrow, from small targets.** -/
theorem isWeakEquivalence_pair_of_small
    {q : ((A.obj (1 : ℕ)).obj (op (morphismIndex n i.val))) _⦋0⦌}
    {hq : (UnitPart.looped i.val (morphismIndex n i.val)).IsTrivialOn q}
    {p : ((A'.obj (1 : ℕ)).obj (op (morphismIndex n (i.val + 1)))) _⦋0⦌}
    {hp : (UnitPart.outOfUnit i (morphismIndex n (i.val + 1))).IsTrivialOn p}
    (w : ∀ C : SegalGamma ⥤ NUpleSimplicialSpace.{w} n,
      (symmMonoidalFun.precomp (A := liftGamma.{w} A) (A' := liftGamma.{w} A')
          (Functor.whiskerRight ι _) C).app (op (zeroIndex n)) ≫
        loopObjectsEval i (A := liftGamma.{w} A) (ULift.up q) (isTrivialOn_up hq) C =
      loopUnitArrowsEval i (A := liftGamma.{w} A') (ULift.up p) (isTrivialOn_up hp) C ≫
        loopTarget i C)
    (w₀ : ∀ Z : SegalGamma ⥤ NUpleSimplicialSpace.{0} n,
      (symmMonoidalFun.precomp ι Z).app (op (zeroIndex n)) ≫ loopObjectsEval i q hq Z =
        loopUnitArrowsEval i p hp Z ≫ loopTarget i Z)
    {C : SegalGamma ⥤ NUpleSimplicialSpace.{w} n} (hC : IsSymmetricMonoidalComplete C)
    (h : ∀ Z : SegalGamma ⥤ NUpleSimplicialSpace.{0} n, IsSymmetricMonoidalComplete Z →
      (HasDuals C → HasDuals Z) → IsWeakEquivalence (hoPullback.lift (w₀ Z))) :
    IsWeakEquivalence (hoPullback.lift (w C)) :=
  HasSmallSupport.isWeakEquivalence_hoPullback_lift (a := functorsFromPrecomp ι)
    (b := functorsFromEval hp) (f := functorsFromEval hq) (g := loopTargetNat i)
    (hasSmallSupport_functorsFrom A') (hasSmallSupport_functorsFrom A)
    (.coherentFrom (isSmallDiagram_pointedCellDiagram _))
    (.coherentFrom (isSmallDiagram_pointedCellDiagram _))
    (.coherentFrom _) (.coherentFrom _) (.coherentFrom _) (.coherentFrom _) w hC fun Z hZ hd =>
      isWeakEquivalence_hoPullback_lift_of_lift (w₀ Z) (w (liftGamma.{w} Z))
        (coherentLift (sourceLiftIso.{w} A' (op (zeroIndex n))) Z)
        (coherentLift (sourceLiftIso.{w} A (op (zeroIndex n))) Z)
        (coherentLift (pointedCellLift _) Z) (coherentLift (pointedCellLift _) Z)
        (precomp_liftGamma ι Z) (eval_liftGamma _ p hp _ Z) (eval_liftGamma _ q hq _ Z)
        (loopTarget_liftGamma i Z) (h Z hZ hd)

/-- **Restriction and the values at a family of arrows, from small targets.** -/
theorem isWeakEquivalence_pairs_of_small {J : Type}
    {q : J → ((A.obj (1 : ℕ)).obj (op (morphismIndex n i.val))) _⦋0⦌}
    {hq : ∀ x, (UnitPart.looped i.val (morphismIndex n i.val)).IsTrivialOn (q x)}
    {p : J → ((A'.obj (1 : ℕ)).obj (op (morphismIndex n (i.val + 1)))) _⦋0⦌}
    {hp : ∀ x, (UnitPart.outOfUnit i (morphismIndex n (i.val + 1))).IsTrivialOn (p x)}
    (w : ∀ C : SegalGamma ⥤ NUpleSimplicialSpace.{w} n,
      (symmMonoidalFun.precomp (A := liftGamma.{w} A) (A' := liftGamma.{w} A')
          (Functor.whiskerRight ι _) C).app (op (zeroIndex n)) ≫
        Pi.lift (fun x => loopObjectsEval i (A := liftGamma.{w} A) (ULift.up (q x))
          (isTrivialOn_up (hq x)) C) =
      Pi.lift (fun x => loopUnitArrowsEval i (A := liftGamma.{w} A') (ULift.up (p x))
          (isTrivialOn_up (hp x)) C) ≫ Limits.Pi.map fun _ : J => loopTarget i C)
    (w₀ : ∀ Z : SegalGamma ⥤ NUpleSimplicialSpace.{0} n,
      (symmMonoidalFun.precomp ι Z).app (op (zeroIndex n)) ≫
        Pi.lift (fun x => loopObjectsEval i (q x) (hq x) Z) =
      Pi.lift (fun x => loopUnitArrowsEval i (p x) (hp x) Z) ≫
        Limits.Pi.map fun _ : J => loopTarget i Z)
    {C : SegalGamma ⥤ NUpleSimplicialSpace.{w} n} (hC : IsSymmetricMonoidalComplete C)
    (h : ∀ Z : SegalGamma ⥤ NUpleSimplicialSpace.{0} n, IsSymmetricMonoidalComplete Z →
      (HasDuals C → HasDuals Z) → IsWeakEquivalence (hoPullback.lift (w₀ Z))) :
    IsWeakEquivalence (hoPullback.lift (w C)) :=
  HasSmallSupport.isWeakEquivalence_hoPullback_lift (a := functorsFromPrecomp ι)
    (b := piConstruction.lift fun x => functorsFromEval (hp x))
    (f := piConstruction.lift fun x => functorsFromEval (hq x))
    (g := piConstruction.map fun _ : J => loopTargetNat i)
    (hasSmallSupport_functorsFrom A') (hasSmallSupport_functorsFrom A)
    (.pi fun _ => .coherentFrom (isSmallDiagram_pointedCellDiagram _))
    (.pi fun _ => .coherentFrom (isSmallDiagram_pointedCellDiagram _))
    (.coherentFrom _) (.coherentFrom _) (.pi fun _ => .coherentFrom _)
    (.pi fun _ => .coherentFrom _) w hC fun Z hZ hd =>
      isWeakEquivalence_hoPullback_lift_of_lift (w₀ Z) (w (liftGamma.{w} Z))
        (coherentLift (sourceLiftIso.{w} A' (op (zeroIndex n))) Z)
        (coherentLift (sourceLiftIso.{w} A (op (zeroIndex n))) Z)
        (piLift fun _ => coherentLift (pointedCellLift _) Z)
        (piLift fun _ => coherentLift (pointedCellLift _) Z) (precomp_liftGamma ι Z)
        (hom_lift_of_lift _ _ fun x => eval_liftGamma _ (p x) (hp x) _ Z)
        (hom_lift_of_lift _ _ fun x => eval_liftGamma _ (q x) (hq x) _ Z)
        (piLift_hom_map _ _ fun _ => loopTarget_liftGamma i Z) (h Z hZ hd)

end StandardForms.AnySize
