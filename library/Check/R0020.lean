/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Knot.BridgeAdditivity.Statements
import Canon.Knot.BridgeAdditivity.Proofs

example : type_of% @Knot.bridgeNumber_add_one_of_isConnectedSum := @Knot.bridgeNumber_add_one_of_isConnectedSum_proved
#print axioms Knot.bridgeNumber_add_one_of_isConnectedSum_proved
