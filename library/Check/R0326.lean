/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Khovanov.Invariance.Statements
import Canon.Khovanov.Invariance.Proofs

example : type_of% @KhovanovB.nonempty_homology_linearEquiv_of_isDiagramOf := @KhovanovB.nonempty_homology_linearEquiv_of_isDiagramOf_proved
#print axioms KhovanovB.nonempty_homology_linearEquiv_of_isDiagramOf_proved
