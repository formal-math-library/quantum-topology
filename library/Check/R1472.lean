/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.QuantumGroup.TransferMatrixSpectra.Statements
import Canon.QuantumGroup.TransferMatrixSpectra.Proofs.BaxterPolynomiality

example : type_of% @QuantumGroup.QuantumAffine.baxterPolynomiality := @QuantumGroup.QuantumAffine.baxterPolynomiality_proved
#print axioms QuantumGroup.QuantumAffine.baxterPolynomiality_proved
