import Canon.CobordismProgram.FreeBoundary.Proofs.DimensionOne
import Canon.StandardForms.AnySize.FreeBoundary.Proofs.UnitSource
import Canon.StandardForms.AnySize.FreeBoundaryOne.Statements

/-!
# The cobordism hypothesis with boundary conditions in dimension one, any size: proof

The bordisms with free boundary are small, so each of the three claims is decided on small pieces
of the target, which are lifts of small targets with duals, where the theorem is known.

## Main results

* `StandardForms.AnySize.free_boundary_one_proved`: the theorem.
-/

universe w

open CategoryTheory HigherCat CobordismLurie CobordismProgram

noncomputable section

namespace StandardForms.AnySize

-- The instance that the statement elaborates to; other imports would pick an equal one.
attribute [local instance 1100] CategoryTheory.CategoryStruct.toQuiver

/-- **The framed cobordism hypothesis with boundary conditions in dimension one, for targets of any
size.**

Route: the source states this as an example of its hypothesis with singularities and derives it
there by adjoining one kind of singular stratum.  Departures: for small targets this is
`CobordismProgram.cobordism_hypothesis_free_boundary_one_proved`, where theories on a line with a
wall are classified first, by `CobordismProgram.Line.isWeakEquivalence_evalCrossing`, and a free
boundary is a wall with nothing on one side, `CobordismProgram.freeBoundary_of_evalCrossing`.  The
source says nothing of the size of the target; for a target of any universe each claim is reduced to
small ones, by `isEssentiallyConstant_symmMonoidalFun_of_small`,
`isWeakEquivalence_unitSourceEval_of_small` and `isWeakEquivalence_ofFiber_of_small`. -/
theorem free_boundary_one_proved
    (C : SegalGamma ⥤ NUpleSimplicialSpace.{w} 1) (hC : IsSymmetricMonoidalComplete C)
    (hD : HasDuals C) :
    IsEssentiallyConstant (symmMonoidalFun (liftGamma.{w} (freeBoundaryBord 0)) C) ∧
      IsWeakEquivalence (liftedEvalHalfInterval 0 C) ∧
        ∀ e : (C.obj (0 : ℕ)).Obj, IsWeakEquivalence (unitSourceArrows.ofFiber (n := 0) C e) :=
  unitSource_classification_of_small _ _ (sourceMap_halfInterval 0) _
    cobordism_hypothesis_free_boundary_one_proved hC hD

end StandardForms.AnySize
