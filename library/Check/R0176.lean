/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Diagram.MoveBound.Statements
import Canon.Diagram.MoveBound.Proofs.LinkBound

example : type_of% @Diagram.reidemeisterMoves_le_iteratedExp := @Diagram.reidemeisterMoves_le_iteratedExp_proved
#print axioms Diagram.reidemeisterMoves_le_iteratedExp_proved
