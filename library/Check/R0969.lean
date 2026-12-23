/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Aarhus.Statements
import Canon.Aarhus.Proofs.RationalSurgery.Final

example : type_of% @Aarhus.integral_rationalSurgery := @Aarhus.integral_rationalSurgery_proved
#print axioms Aarhus.integral_rationalSurgery_proved
