/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Knot.GoussarovMove.Statements
import Canon.Knot.GoussarovMove.Proofs

example : type_of% @Knot.forall_isVassilievOfOrderLE_eq_iff_eqvGen_isGoussarovMove := @Knot.forall_isVassilievOfOrderLE_eq_iff_eqvGen_isGoussarovMove_proved
#print axioms Knot.forall_isVassilievOfOrderLE_eq_iff_eqvGen_isGoussarovMove_proved
