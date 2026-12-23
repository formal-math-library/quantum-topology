/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Quantum.ProtectedGates.Statements
import Canon.Quantum.ProtectedGates.Proofs.CliffordHierarchy

example : type_of% @Quantum.bravyiKoenig_cliffordHierarchy := @Quantum.bravyiKoenig_cliffordHierarchy_proved
#print axioms Quantum.bravyiKoenig_cliffordHierarchy_proved
