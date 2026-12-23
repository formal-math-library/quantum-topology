/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.QuantumGroup.UhRMatrix.Statements
import Canon.QuantumGroup.UhRMatrix.Proofs

example : type_of% @QuantumGroup.UhB.isUniversalRMatrix_rMatrix := @QuantumGroup.UhB.isUniversalRMatrix_rMatrix_proved
#print axioms QuantumGroup.UhB.isUniversalRMatrix_rMatrix_proved
