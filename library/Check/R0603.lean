/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Diagram.TuraevGenus.Statements
import Canon.Diagram.TuraevGenus.Proofs.JonesSpan

example : type_of% @Diagram.PD.breadth_jones_of_isAdequate := @Diagram.PD.breadth_jones_of_isAdequate_proved
#print axioms Diagram.PD.breadth_jones_of_isAdequate_proved
