/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Diagram.MoveBound.Statements
import Canon.Diagram.MoveBound.Proofs.Unknot

example : type_of% @Diagram.reidemeisterMoves_unknot_le := @Diagram.reidemeisterMoves_unknot_le_proved
#print axioms Diagram.reidemeisterMoves_unknot_le_proved
