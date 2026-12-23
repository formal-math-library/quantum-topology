import Canon.CobordismLurie.AnyUniverse
import Canon.CobordismProgram.FreeBoundary

/-!
# Evaluation at the half-interval, for targets of any size

The framed bordisms with free boundary are small, while the target of a field theory may lie in
any universe `w`.  This file gives, for the bordisms lifted to that universe level by level,
evaluation at the lift of the standard framed half-interval: the map that the framed cobordism
hypothesis with boundary conditions is about.

## Main definitions

* `StandardForms.AnySize.liftedEvalHalfInterval n C`: evaluation of the theories on the lifted
  bordisms with free boundary at the lifted half-interval.
-/

universe w

open CategoryTheory HigherCat CobordismLurie CobordismProgram

namespace StandardForms.AnySize

/-- Evaluation at the standard framed half-interval of the theories on the lifted framed bordisms
with free boundary, with values in a `Γ`-object `C` of any universe: a theory goes to its value at
the lift of the half-interval, a 1-morphism of `C`, with the identification that the theory carries
of the source of this value, through its value at the lift of the empty object, with the unit.

See more: lurie-classification-tft-cobordism-hypothesis p.104
Convention: the framed variation of Example 4.3.22, so no equivariance; bordisms, half-interval and empty object are small and lifted level by level to the universe of C; the map on spaces of objects, the levels (0, …, 0), which are the ∞-groupoids of theories when the functors form one. -/
noncomputable def liftedEvalHalfInterval (n : ℕ)
    (C : SegalGamma ⥤ NUpleSimplicialSpace.{w} (n + 1)) :
    (symmMonoidalFun (liftGamma.{w} (freeBoundaryBord n)) C).core ⟶ unitSourceArrows C :=
  unitSourceEval (A := liftGamma.{w} (freeBoundaryBord n)) C (ULift.up (halfInterval n))
    (ULift.up (halfIntervalEmptyEnd n)) (congrArg ULift.up (sourceMap_halfInterval n))

end StandardForms.AnySize
