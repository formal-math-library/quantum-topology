/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Knot.BlanchfieldPairing.Statements
import Canon.Knot.BlanchfieldPairing.Proofs

example : type_of% @Knot.exists_blanchfieldPairing := @Knot.exists_blanchfieldPairing_proved
#print axioms Knot.exists_blanchfieldPairing_proved
