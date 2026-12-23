/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Knot.BallSurface.Statements
import Canon.Knot.BallSurface.Proofs

example : type_of% @Knot.exists_ballSurface_pair_homologyMap_ne := @Knot.exists_ballSurface_pair_homologyMap_ne_proved
#print axioms Knot.exists_ballSurface_pair_homologyMap_ne_proved
