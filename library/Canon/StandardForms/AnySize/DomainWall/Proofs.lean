import Canon.CobordismProgram.DomainWall.Proofs
import Canon.StandardForms.AnySize.DomainWall.Statements
import Canon.StandardForms.AnySize.Proofs.CellEvaluation

/-!
# The framed cobordism hypothesis with domain walls, for targets of any size: proof

Both clauses are decided on small pieces of the target, which are lifts of small targets with
duals, where the theorem is known.

## Main results

* `StandardForms.AnySize.domain_wall_proved`: the theorem.
-/

universe w

open CategoryTheory HigherCat CobordismLurie CobordismProgram

noncomputable section

namespace StandardForms.AnySize

-- The instance that the statement elaborates to; other imports would pick an equal one.
attribute [local instance 1100] CategoryTheory.CategoryStruct.toQuiver

/-- **The framed cobordism hypothesis with domain walls, for targets of any size.**

Route: Lurie reads Example 4.3.23 off Theorem 4.3.11, which he proves from the relative Theorem
4.3.19 and so from Theorem 2.4.18; of this last the framed case 2.4.6 is enough here, and it is
`HigherBord.cobordism_hypothesis_framed_proved`.  For small targets the example is
`CobordismProgram.cobordism_hypothesis_framed_domain_wall_proved`, which names the lemmas for the
other steps; in place of the cone of a functor it treats the bordisms with a wall directly, by
induction on the dimension of the wall.  Further departure: the source says nothing of the size of
the target; for a target of any universe both clauses are decided on small pieces with duals, by
`isEssentiallyConstant_symmMonoidalFun_of_small` and `isWeakEquivalence_evalAt_of_small`. -/
theorem domain_wall_proved (n : ℕ)
    (C : SegalGamma ⥤ NUpleSimplicialSpace.{w} (n + 1)) (hC : IsSymmetricMonoidalComplete C)
    (hd : HasDuals C) :
    IsEssentiallyConstant (symmMonoidalFun (liftGamma.{w} (PBordFrWallGamma n (n + 1))) C) ∧
      IsWeakEquivalence (liftedEvalCrossing n C) :=
  ⟨isEssentiallyConstant_symmMonoidalFun_of_small hC fun Z hZ hdZ =>
      (cobordism_hypothesis_framed_domain_wall_proved n Z hZ (hdZ hd)).1,
    isWeakEquivalence_evalAt_of_small hC _ (PBordFrWallGamma.crossing n) fun Z hZ hdZ =>
      (cobordism_hypothesis_framed_domain_wall_proved n Z hZ (hdZ hd)).2⟩

end StandardForms.AnySize
