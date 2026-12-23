/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.QuantumGroup.Woronowicz.Statements
import Canon.QuantumGroup.Woronowicz.Proofs.Decomposition

example : type_of% @CompactMatrixQuantumGroup.exists_irreducible_decomposition := @CompactMatrixQuantumGroup.exists_irreducible_decomposition_proved
#print axioms CompactMatrixQuantumGroup.exists_irreducible_decomposition_proved
