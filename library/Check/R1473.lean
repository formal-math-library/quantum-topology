/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.QuantumGroup.TransferMatrixSpectra.Statements
import Canon.QuantumGroup.TransferMatrixSpectra.Proofs.TransferMatrixSpectra

example : type_of% @QuantumGroup.QuantumAffine.transferMatrixSpectra := @QuantumGroup.QuantumAffine.transferMatrixSpectra_proved
#print axioms QuantumGroup.QuantumAffine.transferMatrixSpectra_proved
