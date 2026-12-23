/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Hennings.BottomTangle.Statements
import Canon.Hennings.BottomTangle.Proofs

example : type_of% @Hennings.twistFormInvariant_eq_bottomTangleValue := @Hennings.twistFormInvariant_eq_bottomTangleValue_proved
#print axioms Hennings.twistFormInvariant_eq_bottomTangleValue_proved
