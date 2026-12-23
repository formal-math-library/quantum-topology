/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.FoxMilnor.Statements
import Canon.FoxMilnor.Proofs

example : type_of% @FoxMilnor.fox_milnor_sphere := @FoxMilnor.fox_milnor_sphere_proved
#print axioms FoxMilnor.fox_milnor_sphere_proved
