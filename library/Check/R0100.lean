/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.FoxMilnor.Statements
import Canon.FoxMilnor.Proofs.General

example : type_of% @FoxMilnor.fox_milnor := @FoxMilnor.fox_milnor_proved
#print axioms FoxMilnor.fox_milnor_proved
