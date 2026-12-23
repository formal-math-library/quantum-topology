import Canon.CobordismLurie.AnyUniverse
import Canon.CobordismProgram.Noncompact

/-!
# Theories on the noncompact framed surfaces with values in any universe

The noncompact part of the 2-framed bordisms is small, while the target of a field theory may lie in
any universe.  This file gives the evaluation at the framed point of the theories on the noncompact
part lifted to the universe of the target.

## Main definitions

* `StandardForms.AnySize.liftedEvalNcPoint C`: evaluation at the framed point.
-/

universe w

open CategoryTheory HigherCat
open CobordismLurie (liftGamma)
open CobordismProgram (PBordFrNcGamma)

namespace StandardForms.AnySize

/-- Evaluation at the framed point of the theories on the lifted noncompact part of the 2-framed
bordisms, with values in a `Γ`-object `C` of any universe: the map of spaces of objects that sends
`Z` to its value at the lift of the point with its standard framing.

See more: lurie-classification-tft-cobordism-hypothesis p.43; lurie-classification-tft-cobordism-hypothesis p.94
Convention: the map Z ↦ Z(∗) of p.43, not a claim about it; C any Γ-object, not only symmetric monoidal; 2-framed theories on the noncompact part, not all bordisms: Theorem 4.2.11 framed, where (2) is a property of the value, the object alone; spaces of objects, levels (0, 0); bordisms lifted to C's universe. -/
noncomputable def liftedEvalNcPoint (C : SegalGamma ⥤ NUpleSimplicialSpace.{w} 2) :
    (symmMonoidalFun (liftGamma.{w} PBordFrNcGamma) C).core ⟶ (C.obj (1 : ℕ)).core :=
  symmMonoidalFun.evalObj C (ULift.up PBordFrNcGamma.point)

end StandardForms.AnySize
