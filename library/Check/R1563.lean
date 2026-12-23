/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Bordism.UniversalPairing.Statements
import Canon.Bordism.UniversalPairing.Proofs.ClosedPositive

example : type_of% @BordismB.closedUniversalPairing_positive := @BordismB.closedUniversalPairing_positive_proved
#print axioms BordismB.closedUniversalPairing_positive_proved
