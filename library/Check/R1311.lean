/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.QuantumGroup.QuantumAffineQCharacter.Statements
import Canon.QuantumGroup.QuantumAffineQCharacter.Proofs.Algorithm

example : type_of% @QuantumGroup.QuantumAffine.algorithm_computes_qCharacter := @QuantumGroup.QuantumAffine.algorithm_computes_qCharacter_proved
#print axioms QuantumGroup.QuantumAffine.algorithm_computes_qCharacter_proved
