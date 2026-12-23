/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Quantum.Lattice.AutomorphicEquivalence.Statements
import Canon.Quantum.Lattice.AutomorphicEquivalence.Proofs.LiebRobinson

example : type_of% @Quantum.Lattice.norm_commutator_spectralFlow_le := @Quantum.Lattice.norm_commutator_spectralFlow_le_proved
#print axioms Quantum.Lattice.norm_commutator_spectralFlow_le_proved
