/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.QuantumTeichmuller.HyperbolicShadow.Statements
import Canon.QuantumTeichmuller.HyperbolicShadow.Proofs

example : type_of% @QuantumTeichmuller.intertwiner_invariant := @QuantumTeichmuller.intertwiner_invariant_proved
#print axioms QuantumTeichmuller.intertwiner_invariant_proved
