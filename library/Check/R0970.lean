/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Quantum.Lattice.AutomorphicEquivalence.Statements
import Canon.Quantum.Lattice.AutomorphicEquivalence.Proofs.FiniteVolume

example : type_of% @Quantum.Lattice.exists_spectralFlow_groundProjection := @Quantum.Lattice.exists_spectralFlow_groundProjection_proved
#print axioms Quantum.Lattice.exists_spectralFlow_groundProjection_proved
