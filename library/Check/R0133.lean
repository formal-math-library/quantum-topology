/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Diagram.Unknotted.Statements
import Canon.Diagram.Unknotted.Proofs

example : type_of% @Diagram.unknotting_inNP := @Diagram.unknotting_inNP_proved
#print axioms Diagram.unknotting_inNP_proved
