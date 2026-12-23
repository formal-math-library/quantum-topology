/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.QuantumGroup.SchurWeyl.Statements
import Canon.QuantumGroup.SchurWeyl.Proofs.Decomposition

example : type_of% @QuantumGroup.schurWeyl_decomposition := @QuantumGroup.schurWeyl_decomposition_proved
#print axioms QuantumGroup.schurWeyl_decomposition_proved
