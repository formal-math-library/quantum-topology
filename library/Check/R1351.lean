/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.QuantumTeichmuller.TetrahedralWeight.Statements
import Canon.QuantumTeichmuller.TetrahedralWeight.Proofs

example : type_of% @QuantumTeichmuller.tetrahedralWeight_partition_converges := @QuantumTeichmuller.tetrahedralWeight_partition_converges_proved
#print axioms QuantumTeichmuller.tetrahedralWeight_partition_converges_proved
