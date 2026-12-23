/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Surface.CutSystem.Action.Statements
import Canon.Surface.CutSystem.Action.Proofs.FinitelyPresented

example : type_of% @Surface.HomeoMod.isFinitelyPresented := @Surface.HomeoMod.isFinitelyPresented_proved
#print axioms Surface.HomeoMod.isFinitelyPresented_proved
