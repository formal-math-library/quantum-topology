/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Grid.Moves.Statements
import Canon.Grid.Moves.Proofs

example : type_of% @Grid.Diagram.exists_diagram_presents := @Grid.Diagram.exists_diagram_presents_proved
#print axioms Grid.Diagram.exists_diagram_presents_proved
