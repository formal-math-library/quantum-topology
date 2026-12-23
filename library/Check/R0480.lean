/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.LinkPoly.JonesBranchedCover.Statements
import Canon.LinkPoly.JonesBranchedCover.Proofs

example : type_of% @LinkPoly.eval_jones_neg_one_of_knot := @LinkPoly.eval_jones_neg_one_of_knot_proved
#print axioms LinkPoly.eval_jones_neg_one_of_knot_proved
