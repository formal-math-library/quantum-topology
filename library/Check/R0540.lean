/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.CGP.TorelliAction.Statements
import Canon.CGP.TorelliAction.Proofs

example : type_of% @CGP.johnson_generator_infinite_order := @CGP.johnson_generator_infinite_order_proved
#print axioms CGP.johnson_generator_infinite_order_proved
