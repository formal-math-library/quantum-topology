/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.AlgebraicGeometry.GromovWitten.ResolvedConifold.Statements
import Canon.AlgebraicGeometry.GromovWitten.ResolvedConifold.Proofs.LargeNDuality

example : type_of% @GromovWitten.largeNDuality_threeSphere := @GromovWitten.largeNDuality_threeSphere_proved
#print axioms GromovWitten.largeNDuality_threeSphere_proved
