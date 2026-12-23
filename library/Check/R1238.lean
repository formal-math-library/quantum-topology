/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.BorderedKnot.Statements
import Canon.BorderedKnot.Proofs.Invariance

example : type_of% @BorderedKnot.nonempty_homologyIso_of_isDiagramOf := @BorderedKnot.nonempty_homologyIso_of_isDiagramOf_proved
#print axioms BorderedKnot.nonempty_homologyIso_of_isDiagramOf_proved
