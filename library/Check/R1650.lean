/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Knot.BallSurface.Statements
import Canon.Knot.BallSurface.Proofs.DiscPair

example : type_of% @Knot.topologicallyIsotopicRelBoundary_of_isDiscPair := @Knot.topologicallyIsotopicRelBoundary_of_isDiscPair_proved
#print axioms Knot.topologicallyIsotopicRelBoundary_of_isDiscPair_proved
