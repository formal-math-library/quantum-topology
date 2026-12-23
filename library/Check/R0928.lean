/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.QuantumGroup.Woronowicz.Statements
import Canon.QuantumGroup.Woronowicz.Proofs.MatrixCoefficients

example : type_of% @CompactMatrixQuantumGroup.exists_hopfStarSubalgebra_matrixCoefficients := @CompactMatrixQuantumGroup.exists_hopfStarSubalgebra_matrixCoefficients_proved
#print axioms CompactMatrixQuantumGroup.exists_hopfStarSubalgebra_matrixCoefficients_proved
