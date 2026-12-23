/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Geometry.Manifold.LoopGroup.Statements
import Canon.Geometry.Manifold.LoopGroup.Proofs.Correspondence

example : type_of% @LieGroup.quasiHamiltonian_loopSpace_correspondence := @LieGroup.quasiHamiltonian_loopSpace_correspondence_proved
#print axioms LieGroup.quasiHamiltonian_loopSpace_correspondence_proved
