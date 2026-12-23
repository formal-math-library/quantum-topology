/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Knot.TwoBridgeLink.Statements
import Canon.Knot.TwoBridgeLink.Proofs

example : type_of% @Knot.orientationPreservingEquivalent_of_isTwoBridgeLink := @Knot.orientationPreservingEquivalent_of_isTwoBridgeLink_proved
#print axioms Knot.orientationPreservingEquivalent_of_isTwoBridgeLink_proved
