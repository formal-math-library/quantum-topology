/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Surface.CutSystem.Action.Statements
import Canon.Surface.CutSystem.Action.Proofs

example : type_of% @Surface.HomeoMod.isPretransitive_and_exists_coprod_lift := @Surface.HomeoMod.isPretransitive_and_exists_coprod_lift_proved
#print axioms Surface.HomeoMod.isPretransitive_and_exists_coprod_lift_proved
