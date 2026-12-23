/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Quantum.NLTS.Statements
import Canon.Quantum.NLTS.Proofs.Depth

example : type_of% @Quantum.exists_stabilizer_hamiltonians_depth_log := @Quantum.exists_stabilizer_hamiltonians_depth_log_proved
#print axioms Quantum.exists_stabilizer_hamiltonians_depth_log_proved
