/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Bordism.UniversalPairing.Statements
import Canon.Bordism.UniversalPairing.Proofs.WellDefined

example : type_of% @BordismB.universalPairing_wellDefined := @BordismB.universalPairing_wellDefined_proved
#print axioms BordismB.universalPairing_wellDefined_proved
