/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.LinkPoly.JonesBranchedCover.Statements
import Canon.LinkPoly.JonesBranchedCover.Proofs

example : type_of% @LinkPoly.norm_eval_jones_neg_one := @LinkPoly.norm_eval_jones_neg_one_proved
#print axioms LinkPoly.norm_eval_jones_neg_one_proved
