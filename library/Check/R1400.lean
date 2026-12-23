/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Knot.MontesinosClassification.Statements
import Canon.Knot.MontesinosClassification.Proofs.BridgeNumber

example : type_of% @Knot.IsMontesinosLink.linkBridgeNumber_eq_length := @Knot.IsMontesinosLink.linkBridgeNumber_eq_length_proved
#print axioms Knot.IsMontesinosLink.linkBridgeNumber_eq_length_proved
