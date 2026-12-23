/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.QuantumGroup.Yangian.Statements
import Canon.QuantumGroup.Yangian.Proofs

example : type_of% @QuantumGroup.Yangian.irreducible_classification := @QuantumGroup.Yangian.irreducible_classification_proved
#print axioms QuantumGroup.Yangian.irreducible_classification_proved
