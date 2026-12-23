/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Knot.TransverseCLink.Statements
import Canon.Knot.TransverseCLink.Proofs

example : type_of% @Knot.exists_isQuasipositive_of_isTransverseToSphere := @Knot.exists_isQuasipositive_of_isTransverseToSphere_proved
#print axioms Knot.exists_isQuasipositive_of_isTransverseToSphere_proved
