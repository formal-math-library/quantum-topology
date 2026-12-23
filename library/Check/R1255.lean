/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.QuantumGroup.QuantumQuiver.Statements
import Canon.QuantumGroup.QuantumQuiver.Proofs

example : type_of% @QuantumGroup.exists_central_equivariant_frobeniusEmbedding_quantumQuiver := @QuantumGroup.exists_central_equivariant_frobeniusEmbedding_quantumQuiver_proved
#print axioms QuantumGroup.exists_central_equivariant_frobeniusEmbedding_quantumQuiver_proved
