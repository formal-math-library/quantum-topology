/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Knot.BlanchfieldPairing.Statements
import Canon.Knot.BlanchfieldPairing.Proofs

example : type_of% @Knot.exists_blanchfieldIsometry_seifertModule := @Knot.exists_blanchfieldIsometry_seifertModule_proved
#print axioms Knot.exists_blanchfieldIsometry_seifertModule_proved
