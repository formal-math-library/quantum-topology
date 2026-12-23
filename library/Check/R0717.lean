/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.MarkedSurface.TaggedArc.Statements
import Canon.MarkedSurface.TaggedArc.Proofs.FlipTheorems

example : type_of% @MarkedSurface.signedAdjacency_sameExchangeType := @MarkedSurface.signedAdjacency_sameExchangeType_proved
#print axioms MarkedSurface.signedAdjacency_sameExchangeType_proved
