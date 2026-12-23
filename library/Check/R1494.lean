/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.ChernSimons.Classical.Action.Statements
import Canon.ChernSimons.Classical.Action.Proofs

example : type_of% @ChernSimons.chernSimons_exponentiatedAction := @ChernSimons.chernSimons_exponentiatedAction_proved
#print axioms ChernSimons.chernSimons_exponentiatedAction_proved
