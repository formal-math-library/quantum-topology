/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Geometry.Manifold.QuasiHamiltonian.Statements
import Canon.Geometry.Manifold.QuasiHamiltonian.Proofs.Reduction

example : type_of% @LieGroup.quasiHamiltonian_symplectic_reduction := @LieGroup.quasiHamiltonian_symplectic_reduction_proved
#print axioms LieGroup.quasiHamiltonian_symplectic_reduction_proved
