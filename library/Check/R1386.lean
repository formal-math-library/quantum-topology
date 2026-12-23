/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.AlgebraicGeometry.Hamiltonian.FieldTheory.Statements
import Canon.AlgebraicGeometry.Hamiltonian.FieldTheory.Proofs.Construction

example : type_of% @HamiltonianAlgebra.exists_ginzburgKazhdan := @HamiltonianAlgebra.exists_ginzburgKazhdan_proved
#print axioms HamiltonianAlgebra.exists_ginzburgKazhdan_proved
