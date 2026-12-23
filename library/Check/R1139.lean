/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Manifold3.TorusDecomposition.Statements
import Canon.Manifold3.TorusDecomposition.Proofs.Uniqueness

example : type_of% @Manifold3.smoothAmbientIsotopic_of_fewest_tori := @Manifold3.smoothAmbientIsotopic_of_fewest_tori_proved
#print axioms Manifold3.smoothAmbientIsotopic_of_fewest_tori_proved
