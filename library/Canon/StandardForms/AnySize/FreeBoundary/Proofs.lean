import Canon.CobordismProgram.FreeBoundary.Proofs
import Canon.StandardForms.AnySize.FreeBoundary.Proofs.UnitSource
import Canon.StandardForms.AnySize.FreeBoundary.Statements

/-!
# The cobordism hypothesis with boundary conditions for targets of any size: proof

The bordisms with free boundary are small, so each of the three claims is decided on small pieces
of the target, which are lifts of small targets with duals, where the theorem is known.

## Main results

* `StandardForms.AnySize.free_boundary_proved`: the theorem.
-/

universe w

open CategoryTheory HigherCat CobordismLurie CobordismProgram

noncomputable section

namespace StandardForms.AnySize

-- The instance that the statement elaborates to; other imports would pick an equal one.
attribute [local instance 1100] CategoryTheory.CategoryStruct.toQuiver

/-- **The framed cobordism hypothesis with boundary conditions, for targets of any size.**

Route: the source states this as an example of its hypothesis with singularities and derives it
there by adjoining one kind of singular stratum.  Departures: for small targets this is
`CobordismProgram.cobordism_hypothesis_free_boundary_proved`, where theories with a domain wall are
classified first, by `CobordismProgram.cobordism_hypothesis_framed_domain_wall_proved`, and a free
boundary is a wall with nothing on one side, `CobordismProgram.freeBoundary_of_evalCrossing`.  The
source says nothing of the size of the target; for a target of any universe each claim is reduced to
small ones, by `isEssentiallyConstant_symmMonoidalFun_of_small`,
`isWeakEquivalence_unitSourceEval_of_small` and `isWeakEquivalence_ofFiber_of_small`. -/
theorem free_boundary_proved (n : ℕ)
    (C : SegalGamma ⥤ NUpleSimplicialSpace.{w} (n + 1)) (hC : IsSymmetricMonoidalComplete C)
    (hD : HasDuals C) :
    IsEssentiallyConstant (symmMonoidalFun (liftGamma.{w} (freeBoundaryBord n)) C) ∧
      IsWeakEquivalence (liftedEvalHalfInterval n C) ∧
        ∀ e : (C.obj (0 : ℕ)).Obj, IsWeakEquivalence (unitSourceArrows.ofFiber C e) :=
  unitSource_classification_of_small _ _ (sourceMap_halfInterval n) _
    (cobordism_hypothesis_free_boundary_proved n) hC hD

end StandardForms.AnySize
