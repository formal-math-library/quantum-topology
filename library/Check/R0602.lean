/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Diagram.TuraevGenus.Statements
import Canon.Diagram.TuraevGenus.Proofs.JonesSpan

example : type_of% @Diagram.PD.breadth_jones_le_numCrossings_sub_turaevGenus := @Diagram.PD.breadth_jones_le_numCrossings_sub_turaevGenus_proved
#print axioms Diagram.PD.breadth_jones_le_numCrossings_sub_turaevGenus_proved
