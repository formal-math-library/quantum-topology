/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Crystal.GlobalBasis.Statements
import Canon.Crystal.GlobalBasis.Proofs

example : type_of% @QuantumGroup.global_basis_existence := @QuantumGroup.global_basis_existence_proved
#print axioms QuantumGroup.global_basis_existence_proved
