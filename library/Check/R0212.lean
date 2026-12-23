/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Crystal.HighestWeight.Statements
import Canon.Crystal.HighestWeight.Proofs

example : type_of% @QuantumGroup.crystal_basis_existence_uniqueness := @QuantumGroup.crystal_basis_existence_uniqueness_proved
#print axioms QuantumGroup.crystal_basis_existence_uniqueness_proved
