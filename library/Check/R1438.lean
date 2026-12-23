/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Homfly.TorusKnotRecursion.Statements
import Canon.Homfly.TorusKnotRecursion.Proofs

example : type_of% @Homfly.TorusKnot.torusKnot_topologicalRecursion := @Homfly.TorusKnot.torusKnot_topologicalRecursion_proved
#print axioms Homfly.TorusKnot.torusKnot_topologicalRecursion_proved
