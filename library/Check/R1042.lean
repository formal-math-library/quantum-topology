/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Knot.TwoBridgeLink.Statements
import Canon.Knot.TwoBridgeLink.Proofs.OrientedInvariance

example : type_of% @Knot.eq_and_modEq_of_isSchubertTwoBridge := @Knot.eq_and_modEq_of_isSchubertTwoBridge_proved
#print axioms Knot.eq_and_modEq_of_isSchubertTwoBridge_proved
