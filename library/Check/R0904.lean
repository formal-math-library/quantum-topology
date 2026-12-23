/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Knot.Trotter.Statements
import Canon.Knot.Trotter.Proofs

example : type_of% @Knot.sEquivalent_of_isSphereSeifertMatrix := @Knot.sEquivalent_of_isSphereSeifertMatrix_proved
#print axioms Knot.sEquivalent_of_isSphereSeifertMatrix_proved
