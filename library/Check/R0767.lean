/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.QuantumTeichmuller.Representation.Statements
import Canon.QuantumTeichmuller.Representation.Proofs

example : type_of% @QuantumTeichmuller.irreducible_representations_classification := @QuantumTeichmuller.irreducible_representations_classification_proved
#print axioms QuantumTeichmuller.irreducible_representations_classification_proved
