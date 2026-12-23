/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Diagram.Unknotted.Statements
import Canon.Diagram.Unknotted.Proofs.Knottedness

example : type_of% @Diagram.knottedness_inNP := @Diagram.knottedness_inNP_proved
#print axioms Diagram.knottedness_inNP_proved
