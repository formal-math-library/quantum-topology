/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.ColoredJones.RossoJones.Statements
import Canon.ColoredJones.RossoJones.Proofs

example : type_of% @QuantumInvariant.isLinkValue_torusKnot := @QuantumInvariant.isLinkValue_torusKnot_proved
#print axioms QuantumInvariant.isLinkValue_torusKnot_proved
