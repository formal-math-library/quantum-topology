/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.LinkPoly.UnnormalizedJones.Statements
import Canon.LinkPoly.UnnormalizedJones.Proofs

example : type_of% @LinkPoly.unnormalizedJones_eq_of_isDiagramOf := @LinkPoly.unnormalizedJones_eq_of_isDiagramOf_proved
#print axioms LinkPoly.unnormalizedJones_eq_of_isDiagramOf_proved
