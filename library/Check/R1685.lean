/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.InstantonFloer.Closed.Statements
import Canon.InstantonFloer.Closed.Proofs.EulerProved

example : type_of% @InstantonFloer.Closed.eulerChar_instantonHomology := @InstantonFloer.Closed.eulerChar_instantonHomology_proved
#print axioms InstantonFloer.Closed.eulerChar_instantonHomology_proved
