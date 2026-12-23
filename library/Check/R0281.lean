/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Grid.Tau.Statements
import Canon.Grid.Tau.Proofs

example : type_of% @Grid.Diagram.tau_eq_of_presents := @Grid.Diagram.tau_eq_of_presents_proved
#print axioms Grid.Diagram.tau_eq_of_presents_proved
