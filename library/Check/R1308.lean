/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.QuantumGroup.QuantumAffineQCharacter.Statements
import Canon.QuantumGroup.QuantumAffineQCharacter.Proofs.RingHom

example : type_of% @QuantumGroup.QuantumAffine.qCharacter_ringHom := @QuantumGroup.QuantumAffine.qCharacter_ringHom_proved
#print axioms QuantumGroup.QuantumAffine.qCharacter_ringHom_proved
