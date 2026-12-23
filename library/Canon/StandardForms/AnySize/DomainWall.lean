import Canon.CobordismLurie.AnyUniverse
import Canon.CobordismProgram.DomainWall

/-!
# Evaluation at the interval that crosses the wall, for targets of any size

The framed bordisms with a domain wall are small, while the target of a field theory may lie in
any universe `w`.  This file gives, for the bordisms lifted to that universe level by level,
evaluation at the lift of the standard framed interval that crosses the wall once: the map that
the framed cobordism hypothesis with domain walls is about.

## Main definitions

* `StandardForms.AnySize.liftedEvalCrossing n C`: evaluation of the theories on the lifted framed
  bordisms with a domain wall at the lifted crossing interval.
-/

universe w

open CategoryTheory HigherCat CobordismLurie CobordismProgram

namespace StandardForms.AnySize

/-- Evaluation of the theories on the lifted framed bordisms with a domain wall, of dimension
`n + 1` and with values in a `Γ`-object `C` of any universe, at the lift of the standard framed
interval that crosses the wall once: the map from the space of these theories to the space of all
1-morphisms of `C⟨1⟩` that sends a theory to its value there, a 1-morphism from its value at a
framed point in the negative part to its value at a framed point in the positive part.

See more: lurie-classification-tft-cobordism-hypothesis p.104
Convention: both parts are framed, so the datum has no equivariance; the small bordisms and the interval are lifted level by level to the universe of C; the space of theories is the level (0, …, 0) of the functor space; C is any Γ-object, as for evaluation at the point. -/
noncomputable def liftedEvalCrossing (n : ℕ)
    (C : SegalGamma ⥤ NUpleSimplicialSpace.{w} (n + 1)) :
    (symmMonoidalFun (liftGamma.{w} (PBordFrWallGamma n (n + 1))) C).core ⟶
      oneMorphisms (C.obj (1 : ℕ)) :=
  symmMonoidalFun.evalAt (A := liftGamma.{w} (PBordFrWallGamma n (n + 1))) C _
    (ULift.up (PBordFrWallGamma.crossing n))

end StandardForms.AnySize
