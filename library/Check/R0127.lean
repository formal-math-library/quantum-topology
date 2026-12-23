/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.QuantumGroup.Triangular.Statements
import Canon.QuantumGroup.Triangular.Proofs

example : type_of% @QuantumGroup.triangular_decomposition := @QuantumGroup.triangular_decomposition_proved
#print axioms QuantumGroup.triangular_decomposition_proved
