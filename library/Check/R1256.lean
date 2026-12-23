/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.QuantumGroup.QuantumQuiver.Reduction.Statements
import Canon.QuantumGroup.QuantumQuiver.Reduction.Proofs.Azumaya

example : type_of% @QuantumGroup.exists_frobenius_reduction_isAzumaya_quantumQuiver := @QuantumGroup.exists_frobenius_reduction_isAzumaya_quantumQuiver_proved
#print axioms QuantumGroup.exists_frobenius_reduction_isAzumaya_quantumQuiver_proved
