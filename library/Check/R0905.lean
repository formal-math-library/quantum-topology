/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Knot.Trotter.Statements
import Canon.Knot.Trotter.Proofs

example : type_of% @Matrix.sEquivalent_iff_blanchfieldIsometric := @Matrix.sEquivalent_iff_blanchfieldIsometric_proved
#print axioms Matrix.sEquivalent_iff_blanchfieldIsometric_proved
