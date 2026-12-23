/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Knot.TransverseCLink.Statements
import Canon.Knot.TransverseCLink.Proofs

example : type_of% @Knot.exists_isTransverseCLinkOf_of_isQuasipositive := @Knot.exists_isTransverseCLinkOf_of_isQuasipositive_proved
#print axioms Knot.exists_isTransverseCLinkOf_of_isQuasipositive_proved
