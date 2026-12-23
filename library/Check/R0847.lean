/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Knot.ConwayKnot.Statements
import Canon.Knot.ConwayKnot.Proofs

example : type_of% @Knot.conwayKnot_not_isSlice := @Knot.conwayKnot_not_isSlice_proved
#print axioms Knot.conwayKnot_not_isSlice_proved
