/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.QuantumGroup.QuantumAffineQCharacter.BorelComparison.Statements
import Canon.QuantumGroup.QuantumAffineQCharacter.BorelComparison.Proofs

example : type_of% @ComparisonTheorems.QCharacter.qCharacter_restrict := @ComparisonTheorems.QCharacter.qCharacter_restrict_proved
#print axioms ComparisonTheorems.QCharacter.qCharacter_restrict_proved
