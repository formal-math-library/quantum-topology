/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Geometry.Manifold.QuasiHamiltonian.Statements
import Canon.Geometry.Manifold.QuasiHamiltonian.Proofs.DoubleConjugacy

example : type_of% @LieGroup.isQuasiHamiltonian_double_and_conjugacyClass := @LieGroup.isQuasiHamiltonian_double_and_conjugacyClass_proved
#print axioms LieGroup.isQuasiHamiltonian_double_and_conjugacyClass_proved
