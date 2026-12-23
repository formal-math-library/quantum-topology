/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.WRT.IntegralLattice.Statements
import Canon.WRT.IntegralLattice.Proofs.Freeness

example : type_of% @WRT.exists_basis_lattice := @WRT.exists_basis_lattice_proved
#print axioms WRT.exists_basis_lattice_proved
