/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.QuantumGroup.PBW.Statements
import Canon.QuantumGroup.PBW.Proofs

example : type_of% @QuantumGroup.pbw_basis := @QuantumGroup.pbw_basis_proved
#print axioms QuantumGroup.pbw_basis_proved
