/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Tait.Statements
import Canon.Tait.Proofs

example : type_of% @Tait.numCrossings_le_of_forall_isDiagramOf := @Tait.numCrossings_le_of_forall_isDiagramOf_proved
#print axioms Tait.numCrossings_le_of_forall_isDiagramOf_proved
