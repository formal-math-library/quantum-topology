/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Crystal.GlobalBasis.Statements
import Canon.Crystal.GlobalBasis.Proofs

example : type_of% @QuantumGroup.canonical_basis_eq_global_basis := @QuantumGroup.canonical_basis_eq_global_basis_proved
#print axioms QuantumGroup.canonical_basis_eq_global_basis_proved
