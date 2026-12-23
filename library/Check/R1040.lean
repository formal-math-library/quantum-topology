/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Knot.TwoBridgeLink.Statements
import Canon.Knot.TwoBridgeLink.Proofs.FractionInvariance

example : type_of% @Knot.eq_and_modEq_of_isTwoBridgeLink := @Knot.eq_and_modEq_of_isTwoBridgeLink_proved
#print axioms Knot.eq_and_modEq_of_isTwoBridgeLink_proved
