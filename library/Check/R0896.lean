/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.QuantumGroup.UhMultiplicativeRMatrix.Statements
import Canon.QuantumGroup.UhMultiplicativeRMatrix.Proofs

example : type_of% @QuantumGroup.UhB.multiplicativeRMatrix_isUniversalRMatrix := @QuantumGroup.UhB.multiplicativeRMatrix_isUniversalRMatrix_proved
#print axioms QuantumGroup.UhB.multiplicativeRMatrix_isUniversalRMatrix_proved
