/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Khovanov.ColouredHomology.Statements.Statements
import Canon.Khovanov.ColouredHomology.Statements.Proofs

example : type_of% @Diagram.PD.coloured_khovanov_homology := @Diagram.PD.coloured_khovanov_homology_proved
#print axioms Diagram.PD.coloured_khovanov_homology_proved
