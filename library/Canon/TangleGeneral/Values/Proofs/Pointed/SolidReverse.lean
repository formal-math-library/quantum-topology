import Canon.TangleGeneral.Values.Proofs.ClassTransfer.Summand
import Canon.TangleGeneral.Values.Proofs.Mirror.Shapes
import Canon.TangleGeneral.Values.Proofs.Pointed.SolidBottom

/-!
# The bottom plane of the based solid read backwards

Reading a later direction backwards commutes with taking based fibres over the first one.  So the
bottom plane of the based solid read backwards in its second direction, where the upper caps lie,
is the based plane of the truncation read backwards in its last direction, with the same base
object and the same universal caps.

## Main results

* `TangleGeneral.Values.reverseLoopIso`: based fibres commute with reading backwards.
* `TangleGeneral.Values.reverseBasedPlaneIso`, `reverseBasedPlaneIso_point`
* `TangleGeneral.Values.bottomPlaneReverseIso`, `bottomPlaneReverseIso_point`
* `TangleGeneral.Values.preimage_capClasses_bottomPlaneReverseIso`
-/

open CategoryTheory Simplicial Opposite HigherCat
open CobordismGeneral.Values (revDirections revDirections_comp_eval)
open Canon (mapSpace)

noncomputable section

namespace TangleGeneral.Values

/-- Putting a first entry commutes with reading a later direction backwards. -/
theorem consFunctor_comp_revDirections {n : ℕ} (i : Fin n) :
    consFunctor n ⋙ revDirections i.succ =
      (𝟭 SimplexCategory).prod (revDirections i) ⋙ consFunctor n := by
  refine Functor.pi_ext _ _ fun l ↦ ?_
  rw [Functor.assoc, Functor.assoc, revDirections_comp_eval, ← Functor.assoc, consFunctor,
    Functor.pi'_eval]
  induction l using Fin.cases with
  | zero =>
    rw [if_neg (Fin.succ_ne_zero i).symm]
    rfl
  | succ l =>
    rw [Fin.cases_succ]
    simp only [Fin.succ_inj]
    exact congrArg (CategoryTheory.Prod.snd SimplexCategory (Fin n → SimplexCategory) ⋙ ·)
      (revDirections_comp_eval i l).symm

section Loop

variable {n : ℕ} (i : Fin n) (X : Local.Diagram (n + 1)) (x : NUpleSimplicialSpace.Obj X)

/-- The base object, read backwards. -/
theorem app_map_toZero_reverse :
    (X.map (toZero ((revDirections i.succ).obj (zeroIndex (n + 1)))).op ≫
      (Iso.refl ((revDirections i.succ).op ⋙ X)).hom.app (op (zeroIndex (n + 1)))).app
        (op ⦋0⦌) x = x :=
  ConcreteCategory.congr_hom (NatTrans.congr_app
    ((congrArg (· ≫ 𝟙 _) (map_toZero_zeroIndex X)).trans (Category.id_comp _)) (op ⦋0⦌)) x

/-- **Based fibres over the first direction commute with reading a later one backwards.** -/
def reverseLoopIso : reverse i (loopFibre X x) ≅ loopFibre (reverse i.succ X) x :=
  loopFibreTransport (eqToIso (consFunctor_comp_revDirections i)) (Iso.refl _)
    (app_map_toZero_reverse i X x)

/-- The degenerate loops correspond. -/
theorem reverseLoopIso_loopPoint :
    ((reverseLoopIso i X x).hom.app (op (zeroIndex n))).app (op ⦋0⦌) (loopPoint X x) =
      loopPoint (reverse i.succ X) x :=
  (ConcreteCategory.congr_hom (NatTrans.congr_app
    ((congrArg (· ≫ (reverseLoopIso i X x).hom.app (op (zeroIndex n)))
      (map_toZero_zeroIndex (loopFibre X x))).trans (Category.id_comp _)) (op ⦋0⦌)) _).symm.trans
    (loopFibreTransport_loopPoint (eqToIso (consFunctor_comp_revDirections i)) (Iso.refl _)
      (app_map_toZero_reverse i X x))

end Loop

/-- **A based plane read backwards in its second direction is the based plane of the diagram read
backwards in its last one.** -/
def reverseBasedPlaneIso (j : ℕ) (X : Local.Diagram (j + 2)) (x : NUpleSimplicialSpace.Obj X) :
    reverse 1 (basedPlane j X x) ≅ basedPlane j (reverse (Fin.last (j + 1)) X) x :=
  match j, X, x with
  | 0, _, _ => (Iso.refl _)
  | j + 1, X, x => reverseBasedPlaneIso j (loopFibre X x) (loopPoint X x) ≪≫
      basedPlaneCongr j (reverseLoopIso (Fin.last (j + 1)) X x)
        (reverseLoopIso_loopPoint (Fin.last (j + 1)) X x)

/-- The base objects correspond. -/
theorem reverseBasedPlaneIso_point (j : ℕ) (X : Local.Diagram (j + 2))
    (x : NUpleSimplicialSpace.Obj X) :
    ((reverseBasedPlaneIso j X x).hom.app (op (zeroIndex 2))).app (op ⦋0⦌) (basedPoint j X x) =
      basedPoint j (reverse (Fin.last (j + 1)) X) x := by
  induction j
  case zero => rfl
  case succ j ih =>
    exact (congrArg (((basedPlaneCongr j (reverseLoopIso (Fin.last (j + 1)) X x)
      (reverseLoopIso_loopPoint _ X x)).hom.app (op (zeroIndex 2))).app (op ⦋0⦌))
        (ih (loopFibre X x) (loopPoint X x))).trans (basedPlaneCongr_basedPoint j _ _)

variable (j : ℕ) (X : Local.Diagram (j + 3)) (x : NUpleSimplicialSpace.Obj X)

/-- **The bottom plane of the based solid read backwards is the based plane of the truncation read
backwards in its last direction.** -/
def bottomPlaneReverseIso :
    reverse 1 (bottomPlane (basedSolid j X x)) ≅
      basedPlane j (reverse (Fin.last (j + 1)) ((NUpleSimplicialSpace.truncation (j + 2) 1).obj X))
        (truncationBase X x) :=
  Functor.isoWhiskerLeft (revDirections 1).op (bottomPlaneBasedSolidIso j X x) ≪≫
    reverseBasedPlaneIso j _ _

/-- The base objects correspond. -/
theorem bottomPlaneReverseIso_point :
    ((bottomPlaneReverseIso j X x).hom.app (op (zeroIndex 2))).app (op ⦋0⦌)
        (truncationBase (basedSolid j X x) (basedSolidPoint j X x)) =
      basedPoint j
        (reverse (Fin.last (j + 1)) ((NUpleSimplicialSpace.truncation (j + 2) 1).obj X))
        (truncationBase X x) :=
  (congrArg (((reverseBasedPlaneIso j ((NUpleSimplicialSpace.truncation (j + 2) 1).obj X)
    (truncationBase X x)).hom.app (op (zeroIndex 2))).app (op ⦋0⦌))
      (bottomPlaneBasedSolidIso_point j X x)).trans (reverseBasedPlaneIso_point j _ _)

variable {j X x}

/-- The universal caps of the two planes correspond. -/
theorem preimage_capClasses_bottomPlaneReverseIso
    {h : IsPlane (reverse 1 (bottomPlane (basedSolid j X x)))}
    (h' : IsPlane (basedPlane j
      (reverse (Fin.last (j + 1)) ((NUpleSimplicialSpace.truncation (j + 2) 1).obj X))
      (truncationBase X x))) :
    SSet.mapπ₀ (mapSpace.postcomp _ (bottomPlaneReverseIso j X x).hom) ⁻¹' capClasses h' =
      capClasses h :=
  preimage_postcomp_capClasses h' (bottomPlaneReverseIso j X x).hom_inv_id

end TangleGeneral.Values

end
