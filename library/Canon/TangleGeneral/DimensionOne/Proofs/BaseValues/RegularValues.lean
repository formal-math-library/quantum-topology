import Canon.TangleGeneral.DimensionOne.Proofs.BaseValues.MarkedSlices
import Canon.TangleGeneral.DimensionOne.Proofs.BaseValues.ValueAtLabel
import Canon.TangleGeneral.DimensionOne.Proofs.Curves

/-!
# The values of theories on marked curves without horizontal points

Marked curves without horizontal points are labelled slices with times and zero marks.  So the
maps out of them which are constant on the empty tangles are families, indexed by the labels of
slices, of maps out of the cell constant on its boundary, by restriction along one map of diagrams.
At the label of the framed point the value is restriction to the framed point.

## Main definitions

* `TangleGeneral.DimensionOne.curveBase`: the empty tangles among these curves.
* `TangleGeneral.DimensionOne.curveValues C x`: the family of values.

## Main results

* `TangleGeneral.DimensionOne.isWeakEquivalence_curveValues`: theories are families of values.
* `TangleGeneral.DimensionOne.curveValues_evVertex`: the value at the label of the framed point.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits
open HigherBord HigherTangle HigherCat
open TangleGeneral.Slices (labelPlane pointLabel regularSub SlicedLabel
  extendHom_labelledPointMap_toRegular isRegular_point)
open TangleGeneral.Local (evVertex insertAt)
open TangleGeneral.Generation (Marked regularCurves)

noncomputable section

namespace TangleGeneral.DimensionOne

variable {k : ℕ}

/-- The empty tangles among the marked curves without horizontal points. -/
abbrev curveBase (k : ℕ) : IntN (k + 1) ⟶ (regularCurves k).toDiagram :=
  pushout.inl _ _ ≫ regularAttachedPoint k

/-- The empty tangles are a part of the curves without horizontal points. -/
instance mono_curveBase : Mono (curveBase k) :=
  mono_of_mono_fac (show curveBase k ≫ (regularCurves k).ι ≫ Marked.forget k = Tang.empty 0 k 1 by
    rw [curveBase, Category.assoc, regularAttachedPoint_forget, pushout.inl_desc])

/-- Empty slices with intervals are empty tangles with zero marks. -/
theorem timedEmpty_markedSlices :
    timedEmpty (labelPlane 0 k 0) ≫ markedSlices k = 𝟙 _ ≫ curveBase k := by
  rw [Category.id_comp, curveBase, regularAttachedPoint, pushout.inl_desc]
  refine (cancel_mono (regularCurves k).ι).1 ?_
  rw [Local.Sub.lift_ι]
  change (timedEmpty (labelPlane 0 k 0) ≫ suspTimed k 0 ≫ (regularSub 0 k 0).ι) ≫
    Marked.zeroMark k = Tang.empty 0 k 1 ≫ Marked.zeroMark k
  refine congrArg (· ≫ Marked.zeroMark k) ?_
  refine NatTrans.ext (funext fun K => NatTrans.ext (funext fun L =>
    ConcreteCategory.hom_ext _ _ fun I => ?_))
  refine (TangSimplex.eq_empty_of_M_eq_empty _ ?_).trans
    (congrArg (TangSimplex.empty 0) (funext fun i => ?_))
  · exact Set.eq_empty_of_forall_notMem fun x hx => hx.1.elim
  · refine Fin.lastCases (n := k + 0) ?_ (fun j => ?_) i
    · exact IntSimplex.snocFamily_last (K := fun i : Fin (k + 0 + 1) => (K.unop i).len) _ _
    · exact IntSimplex.snocFamily_castSucc (K := fun i : Fin (k + 0 + 1) => (K.unop i).len) _ _ j

variable (C : NUpleSimplicialSpace.{0} (k + (0 + 1))) (x : C.Obj)

/-- **The values at all labels of slices** of the maps out of the marked curves without horizontal
points which are constant on the empty tangles. -/
def curveValues : constFibre (curveBase k) x ⟶
    (ihom (ContinuousMap.yonedaPresheaf extSimplexTop (SlicedLabel 0 k 0))).obj
      (constFibre (representableBoundaryι.{0} (cellIndex (k + (0 + 1)) k)) x) :=
  constFibreMap (𝟙 _) (markedSlices k) timedEmpty_markedSlices x ≫
    timedValues (labelPlane 0 k 0) C x

/-- **Theories on marked curves without horizontal points are families of values.** -/
theorem isWeakEquivalence_curveValues (hS : IsNUpleSegal C)
    (hK : ∀ d, SSet.KanComplex (C.obj d)) :
    Canon.IsWeakEquivalence (curveValues C x) :=
  (isWeakEquivalence_constFibreMap hS hK timedEmpty_markedSlices
    isWeakEquivalence_markedSlices_app x).comp
    ((HigherCat.Bridge.isWeakEquivalence_iff _).2
      (isWeakEquivalence_timedValues (labelPlane 0 k 0) C x hS hK))

/-- The point with the label of constant path is the framed point with zero mark. -/
theorem insertAt_markedSlices :
    (insertAt _ ((extSing.vertexEquiv _).symm (pointLabel 0 k 0)) ≫
        timedPointFamily (labelPlane 0 k 0)) ≫ markedSlices k =
      pushout.inr _ _ ≫ regularAttachedPoint k := by
  rw [insertAt_timedPointFamily, regularAttachedPoint, pushout.inr_desc]
  refine Eq.trans ?_ (show (cellForget.{0} (Nat.le_add_right k 0)).inv ≫
    ((cellForget.{0} (Nat.le_add_right k 0)).hom ≫
      Pointed.pointDesc (S := regularSub 0 k 0) (n := 1) isRegular_point) ≫
        regularMark k = _ from ?_)
  · rw [← extendHom_labelledPointMap_toRegular (k := k) (n := 0)]
    rfl
  · rw [Category.assoc, Iso.inv_hom_id_assoc]
    refine (DimensionZero.desc_comp_hom _ (regularMark k)).trans ?_
    exact congrArg representable.desc (Subtype.ext rfl)

/-- **The value at the label of the framed point is restriction to the framed point.** -/
theorem curveValues_evVertex :
    curveValues C x ≫ evVertex ((extSing.vertexEquiv _).symm (pointLabel 0 k 0)) _ =
      constFibreMap (g := curveBase k) (g' := representableBoundaryι (cellIndex (k + 1) k))
        (representableBoundaryι (cellIndex (k + 1) k) ≫
          representable.desc (Tang.pointIntervals k 1))
        (pushout.inr _ _ ≫ regularAttachedPoint k)
        (by rw [← Category.assoc, ← pushout.condition, Category.assoc]) x := by
  refine (cancel_mono (constFibreι _ x)).1 ?_
  rw [curveValues, Category.assoc (constFibreMap _ _ _ _), timedValues_evVertex, Category.assoc,
    constFibreMap_ι, constFibreMap_ι_assoc, constFibreMap_ι]
  refine congrArg (_ ≫ ·) ((Canon.mapSpace.precomp_comp _ _ _).symm.trans ?_)
  exact congrArg (Canon.mapSpace.precomp · _) insertAt_markedSlices

end TangleGeneral.DimensionOne
