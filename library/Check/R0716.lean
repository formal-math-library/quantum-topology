/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.MarkedSurface.TaggedArc.Statements
import Canon.MarkedSurface.TaggedArc.Proofs.FlipTheorems

example : type_of% @MarkedSurface.flip_signedAdjacency_eq_matrixMutation := @MarkedSurface.flip_signedAdjacency_eq_matrixMutation_proved
#print axioms MarkedSurface.flip_signedAdjacency_eq_matrixMutation_proved
