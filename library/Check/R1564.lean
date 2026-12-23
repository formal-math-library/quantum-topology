/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Bordism.UniversalPairing.Statements
import Canon.Bordism.UniversalPairing.Proofs.Positive

example : type_of% @BordismB.universalPairing_positive := @BordismB.universalPairing_positive_proved
#print axioms BordismB.universalPairing_positive_proved
