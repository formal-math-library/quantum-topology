/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Knot.Arf.Statements
import Canon.Knot.Arf.Proofs

example : type_of% @LinkPoly.eval_jones_I := @LinkPoly.eval_jones_I_proved
#print axioms LinkPoly.eval_jones_I_proved
