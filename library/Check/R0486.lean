/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.LinkPoly.JonesBranchedCover.Statements
import Canon.LinkPoly.JonesBranchedCover.Proofs

example : type_of% @LinkPoly.eval_jones_sixthRoot := @LinkPoly.eval_jones_sixthRoot_proved
#print axioms LinkPoly.eval_jones_sixthRoot_proved
