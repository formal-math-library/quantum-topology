/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Geometry.Manifold.QuasiHamiltonian.Statements
import Canon.Geometry.Manifold.QuasiHamiltonian.Proofs.Fusion

example : type_of% @LieGroup.isQuasiHamiltonian_fusion := @LieGroup.isQuasiHamiltonian_fusion_proved
#print axioms LieGroup.isQuasiHamiltonian_fusion_proved
