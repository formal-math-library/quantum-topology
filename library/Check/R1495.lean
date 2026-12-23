/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.ChernSimons.Classical.Operations.Statements
import Canon.ChernSimons.Classical.Operations.Proofs

example : type_of% @ChernSimons.chernSimons_action_natural_gluing := @ChernSimons.chernSimons_action_natural_gluing_proved
#print axioms ChernSimons.chernSimons_action_natural_gluing_proved
