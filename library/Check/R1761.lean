/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.LanglandsStatement.SatakePinning.Statements
import Canon.LanglandsStatement.SatakePinning.Proofs

example : type_of% @LanglandsStatement.geometricSatake_pinning := @LanglandsStatement.geometricSatake_pinning_proved
#print axioms LanglandsStatement.geometricSatake_pinning_proved
