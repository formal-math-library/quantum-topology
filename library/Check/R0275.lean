/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Grid.Moves.Statements
import Canon.Grid.Moves.Proofs

example : type_of% @Grid.Diagram.reflTransGen_move_of_presents := @Grid.Diagram.reflTransGen_move_of_presents_proved
#print axioms Grid.Diagram.reflTransGen_move_of_presents_proved
