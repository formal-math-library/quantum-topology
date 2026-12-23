/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Knot.BallSurface.Statements
import Canon.Knot.BallSurface.Proofs.ExoticSurfaces

example : type_of% @Knot.exists_exotic_ballSurfaces_of_genus := @Knot.exists_exotic_ballSurfaces_of_genus_proved
#print axioms Knot.exists_exotic_ballSurfaces_of_genus_proved
