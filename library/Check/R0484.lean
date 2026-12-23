/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Knot.Determinant.Statements
import Canon.Knot.Determinant.Proofs

example : type_of% @LinkPoly.norm_eval_jones_neg_one_eq_determinant := @LinkPoly.norm_eval_jones_neg_one_eq_determinant_proved
#print axioms LinkPoly.norm_eval_jones_neg_one_eq_determinant_proved
