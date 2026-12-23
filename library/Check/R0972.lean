/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Quantum.Lattice.AutomorphicEquivalence.Statements
import Canon.Quantum.Lattice.AutomorphicEquivalence.Proofs.InfiniteVolume

example : type_of% @Quantum.Lattice.exists_limit_spectralFlow_bijOn_limitStates := @Quantum.Lattice.exists_limit_spectralFlow_bijOn_limitStates_proved
#print axioms Quantum.Lattice.exists_limit_spectralFlow_bijOn_limitStates_proved
