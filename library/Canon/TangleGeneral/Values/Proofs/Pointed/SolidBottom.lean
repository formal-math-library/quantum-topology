import Canon.TangleGeneral.Targets.Proofs.Restriction
import Canon.TangleGeneral.Values.Proofs.CapGood.Solid
import Canon.TangleGeneral.Values.Proofs.Pointed.LoopTransport
import Canon.TangleGeneral.Values.Proofs.Pointed.Solid

/-!
# The bottom plane of the based solid

Truncation at the last index zero commutes with taking based fibres over the first direction.  So
the bottom plane of the based solid is the based plane of the truncation of the target, with the
same base object.

## Main results

* `TangleGeneral.Values.truncationLoopIso`: based fibres commute with truncation.
* `TangleGeneral.Values.bottomPlaneBasedSolidIso`, `bottomPlaneBasedSolidIso_point`
-/

open CategoryTheory Simplicial Opposite HigherCat

noncomputable section

namespace TangleGeneral.Values

/-- Putting a first entry commutes with appending a zero. -/
theorem consFunctor_comp_appendZero (n : ℕ) :
    consFunctor n ⋙ appendZeroFunctor (n + 1) 1 =
      (𝟭 SimplexCategory).prod (appendZeroFunctor n 1) ⋙ consFunctor (n + 1) := by
  refine Functor.pi_ext _ _ fun i ↦ ?_
  rw [Functor.assoc, Functor.assoc]
  induction i using Fin.cases with
  | zero =>
    rw [show (0 : Fin (n + 2)) = (0 : Fin (n + 1)).castSucc from rfl,
      appendZeroFunctor_comp_eval_castSucc]
    rfl
  | succ i =>
    induction i using Fin.lastCases with
    | last =>
      rw [Fin.succ_last, appendZeroFunctor_comp_eval_last]
      exact congrArg (CategoryTheory.Prod.snd _ _ ⋙ ·)
        (appendZeroFunctor_comp_eval_last n).symm
    | cast i =>
      rw [← Fin.castSucc_succ, appendZeroFunctor_comp_eval_castSucc]
      exact congrArg (CategoryTheory.Prod.snd _ _ ⋙ ·)
        (appendZeroFunctor_comp_eval_castSucc n i).symm

variable {n : ℕ} (X : Local.Diagram (n + 2)) (x : NUpleSimplicialSpace.Obj X)

/-- **Based fibres commute with truncation.** -/
def truncationLoopIso :
    (NUpleSimplicialSpace.truncation n 1).obj (loopFibre X x) ≅
      loopFibre ((NUpleSimplicialSpace.truncation (n + 1) 1).obj X) (truncationBase X x) :=
  loopFibreTransport (eqToIso (consFunctor_comp_appendZero n)) (Iso.refl _)
    (NatTrans.comp_app_apply _ _ _ _)

/-- The degenerate loops commute with truncation. -/
theorem truncationLoopIso_loopPoint :
    ((truncationLoopIso X x).hom.app (op (zeroIndex n))).app (op ⦋0⦌)
        (truncationBase (loopFibre X x) (loopPoint X x)) =
      loopPoint _ (truncationBase X x) :=
  (NatTrans.comp_app_apply _ _ _ _).symm.trans
    (loopFibreTransport_loopPoint (eqToIso (consFunctor_comp_appendZero n)) (Iso.refl _)
      (NatTrans.comp_app_apply _ _ _ _))

/-- Isomorphic diagrams have isomorphic based planes. -/
def basedPlaneCongr (j : ℕ) {A B : Local.Diagram (j + 2)} (e : A ≅ B)
    {a : NUpleSimplicialSpace.Obj A} {b : NUpleSimplicialSpace.Obj B}
    (h : (e.hom.app (op (zeroIndex (j + 2)))).app (op ⦋0⦌) a = b) :
    basedPlane j A a ≅ basedPlane j B b :=
  match j, A, B, e, a, b, h with
  | 0, _, _, e, _, _, _ => (e)
  | j + 1, _, _, e, _, _, h => basedPlaneCongr j (loopFibreCongr e h) (loopFibreCongr_loopPoint e h)

/-- The base objects of isomorphic based planes correspond. -/
theorem basedPlaneCongr_basedPoint (j : ℕ) {A B : Local.Diagram (j + 2)} (e : A ≅ B)
    {a : NUpleSimplicialSpace.Obj A} {b : NUpleSimplicialSpace.Obj B}
    (h : (e.hom.app (op (zeroIndex (j + 2)))).app (op ⦋0⦌) a = b) :
    ((basedPlaneCongr j e h).hom.app (op (zeroIndex 2))).app (op ⦋0⦌) (basedPoint j A a) =
      basedPoint j B b := by
  induction j
  case zero => exact h
  case succ j ih => exact ih (loopFibreCongr e h) (loopFibreCongr_loopPoint e h)

/-- **The bottom plane of the based solid is the based plane of the truncation.** -/
def bottomPlaneBasedSolidIso (j : ℕ) (X : Local.Diagram (j + 3))
    (x : NUpleSimplicialSpace.Obj X) :
    bottomPlane (basedSolid j X x) ≅
      basedPlane j ((NUpleSimplicialSpace.truncation (j + 2) 1).obj X) (truncationBase X x) :=
  match j, X, x with
  | 0, _, _ => (Iso.refl _)
  | j + 1, X, x => bottomPlaneBasedSolidIso j (loopFibre X x) (loopPoint X x) ≪≫
      basedPlaneCongr j (truncationLoopIso X x) (truncationLoopIso_loopPoint X x)

/-- The base objects of the bottom plane and of the truncation correspond. -/
theorem bottomPlaneBasedSolidIso_point (j : ℕ) (X : Local.Diagram (j + 3))
    (x : NUpleSimplicialSpace.Obj X) :
    ((bottomPlaneBasedSolidIso j X x).hom.app (op (zeroIndex 2))).app (op ⦋0⦌)
        (truncationBase (basedSolid j X x) (basedSolidPoint j X x)) =
      basedPoint j ((NUpleSimplicialSpace.truncation (j + 2) 1).obj X) (truncationBase X x) := by
  induction j
  case zero => rfl
  case succ j ih =>
    exact (congrArg (((basedPlaneCongr j (truncationLoopIso X x)
      (truncationLoopIso_loopPoint X x)).hom.app (op (zeroIndex 2))).app (op ⦋0⦌))
        (ih (loopFibre X x) (loopPoint X x))).trans (basedPlaneCongr_basedPoint j _ _)

end TangleGeneral.Values

end
