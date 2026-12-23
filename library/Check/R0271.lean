/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Grid.SignAssignment.Statements
import Canon.Grid.SignAssignment.Proofs

example : type_of% @Grid.exists_signAssignment_and_eq_up_to_gauge := @Grid.exists_signAssignment_and_eq_up_to_gauge_proved
#print axioms Grid.exists_signAssignment_and_eq_up_to_gauge_proved
