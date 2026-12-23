/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Trisection.Dichromatic.Statements
import Canon.Trisection.Dichromatic.Proofs

example : type_of% @Trisection.invariantValue_doubleTriplet_eq_dichromatic := @Trisection.invariantValue_doubleTriplet_eq_dichromatic_proved
#print axioms Trisection.invariantValue_doubleTriplet_eq_dichromatic_proved
